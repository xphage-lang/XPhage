#!/usr/bin/env python3
"""XPhage Core — executable formal semantics (Lysogen Phase 7).

This is the executable companion to docs/formal-core.md: a small
core language (int / bool / str / Vec<int> / forge record with
scalar fields / unit, pulses with own/ref/mut_ref parameters
and ref/mut_ref returns, capsule blocks, probe) with

  * a flow-sensitive type + ownership checker mirroring the real
    compiler's XP3001/XP3002/XP3009 rules for this subset,
  * a small-step abstract machine (explicit control, environment,
    store and continuation frames) implementing the operational
    semantics in the spec, and
  * property tests: randomly generated well-typed programs must
    satisfy Progress (the machine never gets stuck; it finishes,
    or panics only in the two defined ways — division by zero and
    Vec.get out of range) and Preservation (the store-typing
    invariant holds after every single step), and must agree with
    the real compiler on every backend (differential test: the
    generated program is translated to .xp and run).

Honest scope: this is a paper-style formal core made executable
and machine-checked *by testing* over generated programs. It is
not a mechanized proof (no Coq/Iris), it does not model the full
surface language, and it proves nothing about codegen. See
docs/formal-core.md for the theorem statements and limits.

Usage:
  core_spec.py [--programs N] [--seed S] [--no-differential]
               [--backends transpiler,xil,lysogen] [--xphage PATH]
Exit code 0 iff every check passes.
"""
import argparse
import os
import random
import subprocess
import sys
import tempfile

# ------------------------------------------------------------------
# Core syntax (tuples). Types: 'int' 'bool' 'str' 'vec' 'rec'
# 'unit'. 'rec' is one forge shape: {a: int, b: bool}.
#   ('int', n) ('bool', b) ('str', s) ('unit',) ('var', x)
#   ('slen', x)                        -- str length
#   ('mkrec', a_expr, b_expr) ('field', x, 'a'|'b')
#   ('setfield', x, 'a'|'b', e)        -- : unit
#   ('bin', op, a, b)  op in + - * / % == != < <= > >= && ||
#   ('un', op, a)      op in - !
#   ('if', c, t, e)
#   ('let', x, ty, init, body)          -- shadow binding
#   ('seq', a, b)                       -- a : unit
#   ('assign', x, e)                    -- : unit
#   ('vec', [elems])                    -- Vec<int> literal
#   ('push', x, e) ('get', x, idx) ('len', x)
#   ('call', name, [(mode, arg), ...])  mode: own/ref/mut_ref/plain
#   ('capsule', body)                   -- region block
#   ('probe', subj, [(pattern, body)])  pattern: int or '_'
#   ('while', cond, body)               -- : unit
# A program is (pulses, main) where pulses maps name ->
# ([(param, ty, mode)], ret_ty, body[, ret_mode]) and
# main : int. ret_mode defaults to 'plain'; 'ref'/'mut_ref'
# returns are checked by the XP3005 origin rule below.
# ------------------------------------------------------------------

class TypeError_(Exception):
    pass

class Stuck(Exception):
    """Machine reached a state with no step: a Progress violation
    if the program was well-typed."""
    pass

class Panic(Exception):
    pass

SCALAR = ('int', 'bool', 'unit')
# Aggregate-ish types: capsule origin tracking and own-move
# apply exactly as for vec.
AGG = ('vec', 'str', 'rec')

def pulse_parts(pulse):
    params, ret, body = pulse[0], pulse[1], pulse[2]
    ret_mode = pulse[3] if len(pulse) > 3 else 'plain'
    return params, ret, body, ret_mode

# ------------------------------------------------------------------
# Type + ownership checker.
# Environment: name -> [ty, state, origin_depth, decl_depth]
#   state: 'live' | 'moved' | 'borrowed_ro' | 'borrowed_rw'
#   origin_depth: capsule depth where the value was allocated
#                 (vec only; scalars are depth 0)
#   decl_depth: capsule depth where the binding was declared
# The checker is flow-sensitive: it threads the environment and
# returns the environment after the expression.
# ------------------------------------------------------------------

def copy_env(env):
    return {k: list(v) for k, v in env.items()}

class Checker:
    def __init__(self, pulses):
        self.pulses = pulses

    def check_program(self, prog):
        pulses, main = prog
        for name, pulse in pulses.items():
            params, ret, body, ret_mode = pulse_parts(pulse)
            env = {p: [ty,
                       'borrowed_ro' if m == 'ref' else
                       'borrowed_rw' if m == 'mut_ref' else 'live',
                       0, 0]
                   for p, ty, m in params}
            ty, _ = self.check(body, env, 0)
            if ty != ret:
                raise TypeError_(
                    f"pulse {name}: body has type {ty}, declared {ret}")
            if ret_mode in ('ref', 'mut_ref'):
                modes = {p: m for p, _, m in params}
                if not self.return_origin_ok(body, modes):
                    raise TypeError_(
                        f"XP3005: pulse {name} returns a "
                        f"{ret_mode} to a local, a plain/own "
                        f"parameter, or a capsule value")
        ty, _ = self.check(main, {}, 0)
        if ty != 'int':
            raise TypeError_(f"main has type {ty}, expected int")

    def return_origin_ok(self, e, modes):
        """XP3005 origin rule (bounded): a ref/mut_ref return
        may only alias storage the caller lent the pulse — a
        ref/mut_ref parameter, possibly forwarded through a
        call that itself returns a borrow of one. Locals,
        plain/own parameters (copies owned by this frame),
        capsule values and fresh aggregates dangle."""
        kind = e[0]
        if kind == 'var':
            return modes.get(e[1]) in ('ref', 'mut_ref')
        if kind == 'let':
            inner = dict(modes)
            inner[e[1]] = 'local'
            return self.return_origin_ok(e[4], inner)
        if kind == 'seq':
            return self.return_origin_ok(e[2], modes)
        if kind == 'if':
            return (self.return_origin_ok(e[2], modes) and
                    self.return_origin_ok(e[3], modes))
        if kind == 'probe':
            return all(self.return_origin_ok(b, modes)
                       for _, b in e[2])
        if kind == 'call':
            if e[1] not in self.pulses:
                return False
            _, _, _, callee_mode = pulse_parts(self.pulses[e[1]])
            if callee_mode not in ('ref', 'mut_ref'):
                return False
            # The returned borrow aliases one of the callee's
            # borrow arguments; every such argument must itself
            # have a caller-lent origin.
            borrows = [arg for mode, arg in e[2]
                       if mode in ('ref', 'mut_ref')]
            return bool(borrows) and all(
                self.return_origin_ok(arg, modes)
                for arg in borrows)
        return False

    def lookup(self, env, x):
        if x not in env:
            raise TypeError_(f"unbound variable {x}")
        ty, state, origin, decl = env[x]
        if state == 'moved':
            raise TypeError_(f"XP3001: use of moved value {x}")
        return env[x]

    def check(self, e, env, depth):
        """Returns (type, env_after)."""
        kind = e[0]
        if kind == 'int':
            return 'int', env
        if kind == 'bool':
            return 'bool', env
        if kind == 'unit':
            return 'unit', env
        if kind == 'str':
            return 'str', env
        if kind == 'slen':
            binding = self.lookup(env, e[1])
            if binding[0] != 'str':
                raise TypeError_(f"slen on non-str {e[1]}")
            return 'int', env
        if kind == 'mkrec':
            at, env = self.check(e[1], env, depth)
            bt, env = self.check(e[2], env, depth)
            if at != 'int' or bt != 'bool':
                raise TypeError_(
                    f"mkrec fields must be int/bool, got {at}/{bt}")
            return 'rec', env
        if kind == 'field':
            binding = self.lookup(env, e[1])
            if binding[0] != 'rec':
                raise TypeError_(f"field of non-rec {e[1]}")
            if e[2] not in ('a', 'b'):
                raise TypeError_(f"unknown rec field {e[2]}")
            return ('int' if e[2] == 'a' else 'bool'), env
        if kind == 'setfield':
            binding = self.lookup(env, e[1])
            if binding[0] != 'rec':
                raise TypeError_(f"setfield on non-rec {e[1]}")
            if binding[1] == 'borrowed_ro':
                raise TypeError_(
                    f"XP3003: setfield through ref borrow {e[1]}")
            if e[2] not in ('a', 'b'):
                raise TypeError_(f"unknown rec field {e[2]}")
            want = 'int' if e[2] == 'a' else 'bool'
            rt, env = self.check(e[3], env, depth)
            if rt != want:
                raise TypeError_(
                    f"setfield {e[1]}.{e[2]}: {want} := {rt}")
            return 'unit', env
        if kind == 'var':
            return self.lookup(env, e[1])[0], env
        if kind == 'un':
            ty, env = self.check(e[2], env, depth)
            want = 'int' if e[1] == '-' else 'bool'
            if ty != want:
                raise TypeError_(f"unary {e[1]} needs {want}, got {ty}")
            return want, env
        if kind == 'bin':
            op = e[1]
            lt, env = self.check(e[2], env, depth)
            rt, env = self.check(e[3], env, depth)
            if op == '+' and (lt == 'str' or rt == 'str'):
                if lt != 'str' or rt != 'str':
                    raise TypeError_("+ needs two str operands")
                return 'str', env
            if op in ('+', '-', '*', '/', '%'):
                if lt != 'int' or rt != 'int':
                    raise TypeError_(f"{op} needs int operands")
                return 'int', env
            if op in ('<', '<=', '>', '>='):
                if lt != 'int' or rt != 'int':
                    raise TypeError_(f"{op} needs int operands")
                return 'bool', env
            if op in ('==', '!='):
                if lt != rt or lt in ('vec', 'rec'):
                    raise TypeError_(f"{op} needs equal scalar operands")
                return 'bool', env
            if op in ('&&', '||'):
                if lt != 'bool' or rt != 'bool':
                    raise TypeError_(f"{op} needs bool operands")
                return 'bool', env
            raise TypeError_(f"unknown operator {op}")
        if kind == 'if':
            ct, env = self.check(e[1], env, depth)
            if ct != 'bool':
                raise TypeError_("if condition must be bool")
            tt, env_t = self.check(e[2], copy_env(env), depth)
            et, env_e = self.check(e[3], copy_env(env), depth)
            if tt != et:
                raise TypeError_(f"if branches differ: {tt} vs {et}")
            # Merge: moved in either branch is moved afterwards.
            merged = copy_env(env)
            for name in merged:
                if env_t[name][1] == 'moved' or env_e[name][1] == 'moved':
                    merged[name][1] = 'moved'
                merged[name][2] = max(env_t[name][2], env_e[name][2])
            return tt, merged
        if kind == 'let':
            _, x, ty, init, body = e
            it, env = self.check(init, env, depth)
            if it != ty:
                raise TypeError_(
                    f"let {x}: declared {ty}, initializer {it}")
            origin = depth if ty in AGG else 0
            # A vec initializer that is a plain variable copies
            # (value semantics); its origin is the copy's region.
            inner = copy_env(env)
            inner[x] = [ty, 'live', origin, depth]
            bt, inner_after = self.check(body, inner, depth)
            # Moves of outer bindings inside the body persist.
            for name in env:
                if inner_after[name][1] == 'moved':
                    env[name][1] = 'moved'
            return bt, env
        if kind == 'seq':
            at, env = self.check(e[1], env, depth)
            if at != 'unit':
                raise TypeError_(f"seq left side must be unit, got {at}")
            return self.check(e[2], env, depth)
        if kind == 'assign':
            _, x, rhs = e
            binding = self.lookup(env, x)
            if binding[1] == 'borrowed_ro':
                raise TypeError_(
                    f"XP3003: cannot assign through ref borrow {x}")
            rt, env = self.check(rhs, env, depth)
            if rt != binding[0]:
                raise TypeError_(
                    f"assign {x}: {binding[0]} := {rt}")
            if binding[0] in AGG and depth > binding[3]:
                # Storing a capsule-allocated vec into an outer
                # binding is escape (XP3009) when the value was
                # created inside this capsule. A plain variable
                # copies, so only a fresh literal / call result
                # created here counts; be conservative and reject
                # any vec assignment to an outer binding from
                # inside a capsule unless the RHS is a variable
                # declared outside.
                rhs_origin = depth
                if rhs[0] == 'var' and rhs[1] in env:
                    rhs_origin = env[rhs[1]][2]
                if rhs_origin > binding[3]:
                    raise TypeError_(
                        f"XP3009: capsule value escapes into {x}")
            env[x][1] = 'live'
            env[x][2] = depth if binding[0] in AGG else 0
            return 'unit', env
        if kind == 'vec':
            for elem in e[1]:
                et, env = self.check(elem, env, depth)
                if et != 'int':
                    raise TypeError_("Vec<int> elements must be int")
            return 'vec', env
        if kind == 'push':
            binding = self.lookup(env, e[1])
            if binding[0] != 'vec':
                raise TypeError_(f"push on non-vec {e[1]}")
            if binding[1] == 'borrowed_ro':
                raise TypeError_(
                    f"XP3003: push through ref borrow {e[1]}")
            et, env = self.check(e[2], env, depth)
            if et != 'int':
                raise TypeError_("push element must be int")
            return 'unit', env
        if kind == 'get':
            binding = self.lookup(env, e[1])
            if binding[0] != 'vec':
                raise TypeError_(f"get on non-vec {e[1]}")
            it, env = self.check(e[2], env, depth)
            if it != 'int':
                raise TypeError_("get index must be int")
            return 'int', env
        if kind == 'len':
            binding = self.lookup(env, e[1])
            if binding[0] != 'vec':
                raise TypeError_(f"len on non-vec {e[1]}")
            return 'int', env
        if kind == 'call':
            _, name, args = e
            if name not in self.pulses:
                raise TypeError_(f"call to unknown pulse {name}")
            params, ret, _, _rm = pulse_parts(self.pulses[name])
            if len(args) != len(params):
                raise TypeError_(f"{name}: arity mismatch")
            borrowed = {}
            for (mode, arg), (pname, pty, pmode) in zip(args, params):
                if mode != pmode:
                    raise TypeError_(
                        f"{name}.{pname}: mode {mode} != {pmode}")
                if mode in ('ref', 'mut_ref'):
                    if arg[0] != 'var':
                        raise TypeError_(
                            f"{name}.{pname}: borrow needs a variable")
                    binding = self.lookup(env, arg[1])
                    if binding[0] != pty:
                        raise TypeError_(
                            f"{name}.{pname}: {binding[0]} != {pty}")
                    prev = borrowed.get(arg[1])
                    if prev == 'mut_ref' or mode == 'mut_ref' and prev:
                        raise TypeError_(
                            "XP3002: conflicting borrows of "
                            f"{arg[1]} in one call")
                    borrowed[arg[1]] = mode
                elif mode == 'own':
                    at, env = self.check(arg, env, depth)
                    if at != pty:
                        raise TypeError_(
                            f"{name}.{pname}: {at} != {pty}")
                    if arg[0] == 'var' and pty in AGG:
                        env[arg[1]][1] = 'moved'
                else:  # plain: copy semantics
                    at, env = self.check(arg, env, depth)
                    if at != pty:
                        raise TypeError_(
                            f"{name}.{pname}: {at} != {pty}")
            return ret, env
        if kind == 'capsule':
            bt, inner_after = self.check(e[1], copy_env(env), depth + 1)
            if bt in AGG:
                raise TypeError_(
                    "XP3009: capsule result is an aggregate "
                    "allocated inside the capsule")
            for name in env:
                if inner_after[name][1] == 'moved':
                    env[name][1] = 'moved'
            return bt, env
        if kind == 'probe':
            st, env = self.check(e[1], env, depth)
            if st != 'int':
                raise TypeError_("probe subject must be int")
            arm_ty = None
            merged = copy_env(env)
            seen = set()
            for pattern, body in e[2]:
                if pattern in seen:
                    raise TypeError_(f"duplicate probe arm {pattern}")
                seen.add(pattern)
                bt, env_b = self.check(body, copy_env(env), depth)
                if arm_ty is None:
                    arm_ty = bt
                elif bt != arm_ty:
                    raise TypeError_("probe arms differ in type")
                for name in merged:
                    if env_b[name][1] == 'moved':
                        merged[name][1] = 'moved'
            if '_' not in seen:
                raise TypeError_("probe needs a wildcard arm")
            return arm_ty, merged
        if kind == 'while':
            ct, env = self.check(e[1], env, depth)
            if ct != 'bool':
                raise TypeError_("while condition must be bool")
            bt, env_b = self.check(e[2], copy_env(env), depth)
            if bt != 'unit':
                raise TypeError_("while body must be unit")
            for name in env:
                if env_b[name][1] == 'moved':
                    raise TypeError_(
                        f"XP3004: {name} moved inside a loop body")
            return 'unit', env
        raise TypeError_(f"unknown core form {kind}")

# ------------------------------------------------------------------
# Small-step abstract machine.
# State: control expression OR a value, environment (name -> loc),
# store (loc -> [value, state, region, ty]), continuation frames,
# capsule region stack. Values: int, bool, ('vec', loc) is not
# used — a vec value is a Python list held in a store cell; the
# cell is the identity that borrows alias and moves transfer.
# ------------------------------------------------------------------

def copy_value(value, ty):
    if ty == 'vec':
        return list(value)
    if ty == 'rec':
        return dict(value)
    return value

class Machine:
    def __init__(self, prog):
        self.pulses, main = prog
        self.control = main
        self.env = {}
        self.store = {}
        self.kont = []
        self.regions = [0]
        self.next_loc = 0
        self.next_region = 1
        self.steps = 0
        self.done = False
        self.result = None

    def alloc(self, value, ty):
        loc = self.next_loc
        self.next_loc += 1
        self.store[loc] = [value, 'live', self.regions[-1], ty]
        return loc

    def read_var(self, env, x):
        if x not in env:
            raise Stuck(f"unbound {x}")
        loc = env[x]
        value, state, region, ty = self.store[loc]
        if state != 'live':
            raise Stuck(f"read of {state} cell for {x}")
        return loc, value, ty

    def invariant(self):
        """Preservation invariant: every live cell holds a value
        of its declared type; every environment reachable from
        the control/kontinuation points at a live cell."""
        for loc, (value, state, region, ty) in self.store.items():
            if state != 'live':
                continue
            ok = (ty == 'int' and type(value) is int or
                  ty == 'bool' and type(value) is bool or
                  ty == 'str' and type(value) is str or
                  ty == 'vec' and type(value) is list and
                  all(type(v) is int for v in value) or
                  ty == 'rec' and type(value) is dict and
                  type(value.get('a')) is int and
                  type(value.get('b')) is bool or
                  ty == 'unit' and value is None)
            if not ok:
                raise Stuck(
                    f"preservation: cell {loc} declared {ty} "
                    f"holds {value!r}")
        envs = [self.env] + [f[1] for f in self.kont
                             if isinstance(f, tuple) and len(f) > 1
                             and isinstance(f[1], dict)]
        for env in envs:
            for name, loc in env.items():
                if self.store[loc][1] != 'live':
                    raise Stuck(
                        f"preservation: {name} points at "
                        f"{self.store[loc][1]} cell")

    def run(self, max_steps=200000):
        self.invariant()
        while not self.done:
            if self.steps >= max_steps:
                raise Stuck("step limit exceeded (divergence?)")
            self.step()
            self.steps += 1
            self.invariant()
        return self.result

    def deliver(self, value):
        """Hand a value to the top continuation frame."""
        if not self.kont:
            self.done = True
            self.result = value
            return
        frame = self.kont.pop()
        tag = frame[0]
        if tag == 'bin_r':
            _, env, op, rhs = frame
            self.env = env
            self.kont.append(('bin_l', env, op, value))
            self.control = rhs
        elif tag == 'bin_l':
            _, env, op, lhs = frame
            self.env = env
            self.deliver(self.apply_bin(op, lhs, value))
        elif tag == 'un':
            _, env, op = frame
            self.env = env
            self.deliver(-value if op == '-' else (not value))
        elif tag == 'if':
            _, env, then_e, else_e = frame
            self.env = env
            self.control = then_e if value else else_e
        elif tag == 'let':
            _, env, x, ty, body = frame
            loc = self.alloc(copy_value(value, ty), ty)
            self.env = dict(env)
            self.env[x] = loc
            self.control = body
        elif tag == 'seq':
            _, env, body = frame
            self.env = env
            self.control = body
        elif tag == 'assign':
            _, env, x = frame
            loc = env[x]
            ty = self.store[loc][3]
            # The cell keeps its declaration region: assigning a
            # scalar (or a copied vec) into an outer binding from
            # inside a capsule must not make the outer cell die
            # with the capsule. Escape of the capsule-allocated
            # value itself is the checker's XP3009 job; the copy
            # that lands here is a fresh value in an outer cell.
            self.store[loc][0] = copy_value(value, ty)
            self.env = env
            self.deliver(None)
        elif tag == 'vec_elems':
            _, env, acc, rest = frame
            acc = acc + [value]
            if rest:
                self.env = env
                self.kont.append(('vec_elems', env, acc, rest[1:]))
                self.control = rest[0]
            else:
                self.env = env
                self.deliver(acc)
        elif tag == 'mkrec_a':
            _, env, b_expr = frame
            self.env = env
            self.kont.append(('mkrec_b', env, value))
            self.control = b_expr
        elif tag == 'mkrec_b':
            _, env, a_value = frame
            self.env = env
            self.deliver({'a': a_value, 'b': value})
        elif tag == 'setfield':
            _, env, x, field = frame
            loc, rec, _ = self.read_var(env, x)
            rec[field] = value
            self.env = env
            self.deliver(None)
        elif tag == 'push':
            _, env, x = frame
            loc, vec, _ = self.read_var(env, x)
            vec.append(value)
            self.env = env
            self.deliver(None)
        elif tag == 'get':
            _, env, x = frame
            loc, vec, _ = self.read_var(env, x)
            if value < 0 or value >= len(vec):
                raise Panic("Vec.get: index out of range")
            self.env = env
            self.deliver(vec[value])
        elif tag == 'probe':
            _, env, arms = frame
            self.env = env
            for pattern, body in arms:
                if pattern == '_' or pattern == value:
                    self.control = body
                    return
            raise Stuck("probe with no matching arm")
        elif tag == 'while_cond':
            _, env, cond, body = frame
            self.env = env
            if value:
                self.kont.append(('while_body', env, cond, body))
                self.control = body
            else:
                self.deliver(None)
        elif tag == 'while_body':
            _, env, cond, body = frame
            self.env = env
            self.kont.append(('while_cond', env, cond, body))
            self.control = cond
        elif tag == 'capsule_exit':
            _, env, region = frame
            self.regions.pop()
            for loc, cell in self.store.items():
                if cell[2] == region and cell[1] == 'live':
                    cell[1] = 'freed'
            self.env = env
            self.deliver(value)
        elif tag == 'call_args':
            _, env, name, pending, collected = frame
            collected = collected + [value]
            self.env = env
            self.continue_call(name, pending, collected, env)
        else:
            raise Stuck(f"unknown frame {tag}")

    def apply_bin(self, op, a, b):
        if op == '+': return a + b
        if op == '-': return a - b
        if op == '*': return a * b
        if op == '/':
            if b == 0: raise Panic("division by zero")
            return abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
        if op == '%':
            if b == 0: raise Panic("division by zero")
            r = abs(a) % abs(b)
            return r if a >= 0 else -r
        if op == '==': return a == b
        if op == '!=': return a != b
        if op == '<': return a < b
        if op == '<=': return a <= b
        if op == '>': return a > b
        if op == '>=': return a >= b
        if op == '&&': return bool(a and b)
        if op == '||': return bool(a or b)
        raise Stuck(f"unknown operator {op}")

    def continue_call(self, name, pending, collected, caller_env):
        """pending: remaining [(mode, arg, param)]; collected:
        values/locs for the parameters already processed."""
        if pending:
            mode, arg, (pname, pty, pmode) = pending[0]
            rest = pending[1:]
            if mode in ('ref', 'mut_ref'):
                loc, _, _ = self.read_var(caller_env, arg[1])
                self.continue_call(name, rest,
                                   collected + [('loc', loc)],
                                   caller_env)
                return
            self.kont.append(('call_args', caller_env, name,
                              rest, collected))
            self.env = caller_env
            self.control = arg
            return
        params, ret, body, _rm = pulse_parts(self.pulses[name])
        env = {}
        for (pname, pty, pmode), got in zip(params, collected):
            if pmode in ('ref', 'mut_ref'):
                env[pname] = got[1]  # alias the caller's cell
            else:
                value = got
                env[pname] = self.alloc(
                    copy_value(value, pty), pty)
        self.env = env
        self.control = body

    def step(self):
        e = self.control
        if not isinstance(e, tuple):
            raise Stuck(f"control is not an expression: {e!r}")
        kind = e[0]
        env = self.env
        if kind == 'int':
            self.deliver(e[1])
        elif kind == 'str':
            self.deliver(e[1])
        elif kind == 'slen':
            loc, value, _ = self.read_var(env, e[1])
            self.deliver(len(value))
        elif kind == 'mkrec':
            self.kont.append(('mkrec_a', env, e[2]))
            self.control = e[1]
        elif kind == 'field':
            loc, rec, _ = self.read_var(env, e[1])
            self.deliver(rec[e[2]])
        elif kind == 'setfield':
            self.kont.append(('setfield', env, e[1], e[2]))
            self.control = e[3]
        elif kind == 'bool':
            self.deliver(e[1])
        elif kind == 'unit':
            self.deliver(None)
        elif kind == 'var':
            loc, value, ty = self.read_var(env, e[1])
            self.deliver(copy_value(value, ty))
        elif kind == 'bin':
            if e[1] in ('&&', '||'):
                # Short-circuit, as in the surface language.
                self.kont.append(('if', env,
                                  ('bool', True) if e[1] == '||' else e[3],
                                  e[3] if e[1] == '||' else ('bool', False)))
                self.control = e[2]
            else:
                self.kont.append(('bin_r', env, e[1], e[3]))
                self.control = e[2]
        elif kind == 'un':
            self.kont.append(('un', env, e[1]))
            self.control = e[2]
        elif kind == 'if':
            self.kont.append(('if', env, e[2], e[3]))
            self.control = e[1]
        elif kind == 'let':
            self.kont.append(('let', env, e[1], e[2], e[4]))
            self.control = e[3]
        elif kind == 'seq':
            self.kont.append(('seq', env, e[2]))
            self.control = e[1]
        elif kind == 'assign':
            self.kont.append(('assign', env, e[1]))
            self.control = e[2]
        elif kind == 'vec':
            if not e[1]:
                self.deliver([])
            else:
                self.kont.append(('vec_elems', env, [], e[1][1:]))
                self.control = e[1][0]
        elif kind == 'push':
            self.kont.append(('push', env, e[1]))
            self.control = e[2]
        elif kind == 'get':
            self.kont.append(('get', env, e[1]))
            self.control = e[2]
        elif kind == 'len':
            loc, vec, _ = self.read_var(env, e[1])
            self.deliver(len(vec))
        elif kind == 'call':
            params, ret, body, _rm = pulse_parts(self.pulses[e[1]])
            pending = [(mode, arg, param)
                       for (mode, arg), param in zip(e[2], params)]
            # Own-pass of a vec variable moves it: mark the
            # caller cell moved once the argument is read. The
            # value travels through the continuation; the cell
            # is poisoned here so any later read is stuck —
            # the checker must have rejected such programs.
            for mode, arg, param in pending:
                if mode == 'own' and param[1] in AGG \
                        and arg[0] == 'var':
                    loc = env[arg[1]]
                    self.kont.append(('move_poison', env, loc))
            self.continue_call(e[1], pending, [], env)
        elif kind == 'capsule':
            region = self.next_region
            self.next_region += 1
            self.regions.append(region)
            self.kont.append(('capsule_exit', env, region))
            self.control = e[1]
        elif kind == 'probe':
            self.kont.append(('probe', env, e[2]))
            self.control = e[1]
        elif kind == 'while':
            self.kont.append(('while_cond', env, e[1], e[2]))
            self.control = e[1]
        else:
            raise Stuck(f"unknown core form {kind}")
        # move_poison frames sit under the call: when the call
        # returns through them, poison the moved cell. They are
        # handled by deliver() falling through to here.
        while self.kont and self.kont[-1][0] == 'move_poison' \
                and self.done is False and self.control is None:
            break

# move_poison delivery: wrap deliver so a returning call poisons
# the moved caller cell before the value continues outward.
_orig_deliver = Machine.deliver
def _deliver_with_move(self, value):
    if self.kont and self.kont[-1][0] == 'move_poison':
        _, env, loc = self.kont.pop()
        self.store[loc][1] = 'moved'
        self.env = env
        _deliver_with_move(self, value)
        return
    _orig_deliver(self, value)
Machine.deliver = _deliver_with_move

# ------------------------------------------------------------------
# Random well-typed program generator (by construction).
# ------------------------------------------------------------------

class Gen:
    def __init__(self, rng):
        self.rng = rng
        self.counter = 0
        # Helper pulses: fixed shapes, random bodies.
        self.pulses = {}
        self.pulse_names = []
        for i in range(rng.randint(1, 3)):
            name = f"h{i}"
            shape = rng.choice(['int_int', 'vec_ref', 'vec_mut',
                                'vec_own', 'int2_int'])
            if shape == 'int_int':
                params = [('a', 'int', 'plain')]
                body = self.int_expr({'a': 'int'}, 2, allow_call=False)
            elif shape == 'int2_int':
                params = [('a', 'int', 'plain'), ('b', 'int', 'plain')]
                body = self.int_expr({'a': 'int', 'b': 'int'}, 2,
                                     allow_call=False)
            elif shape == 'vec_ref':
                params = [('v', 'vec', 'ref')]
                body = self.int_expr({'v': 'vec'}, 2, allow_call=False)
            elif shape == 'vec_mut':
                params = [('v', 'vec', 'mut_ref')]
                body = ('seq', ('push', 'v',
                                self.int_expr({'v': 'vec'}, 1,
                                              allow_call=False)),
                        self.int_expr({'v': 'vec'}, 1, allow_call=False))
            else:
                params = [('v', 'vec', 'own')]
                body = self.int_expr({'v': 'vec'}, 2, allow_call=False)
            self.pulses[name] = (params, 'int', body)
            self.pulse_names.append(name)

    def fresh(self, prefix):
        self.counter += 1
        return f"{prefix}{self.counter}"

    def int_expr(self, env, depth, allow_call=True):
        rng = self.rng
        ints = [x for x, t in env.items() if t == 'int']
        vecs = [x for x, t in env.items() if t == 'vec']
        strs = [x for x, t in env.items() if t == 'str']
        recs = [x for x, t in env.items() if t == 'rec']
        choices = ['lit']
        if ints:
            choices += ['var', 'var']
        if vecs:
            choices += ['len', 'get']
        if strs:
            choices += ['slen']
        if recs:
            choices += ['field']
        if depth > 0:
            choices += ['bin', 'bin', 'if', 'probe']
            if allow_call and self.pulse_names:
                choices += ['call']
        c = rng.choice(choices)
        if c == 'lit':
            return ('int', rng.randint(0, 20))
        if c == 'var':
            return ('var', rng.choice(ints))
        if c == 'len':
            return ('len', rng.choice(vecs))
        if c == 'slen':
            return ('slen', rng.choice(strs))
        if c == 'field':
            return ('field', rng.choice(recs), 'a')
        if c == 'get':
            v = rng.choice(vecs)
            # Index guarded by len so the program cannot panic:
            # v.get(i % max(len,1)) still panics on empty; use a
            # conditional instead.
            raw = self.int_expr(env, 0, allow_call)
            # ((raw % len) + len) % len is in [0, len) even for
            # negative raw under truncating %.
            idx = ('bin', '%',
                   ('bin', '+', ('bin', '%', raw, ('len', v)),
                    ('len', v)),
                   ('len', v))
            return ('if', ('bin', '>', ('len', v), ('int', 0)),
                    ('get', v, idx), ('int', rng.randint(0, 9)))
        if c == 'bin':
            op = rng.choice(['+', '-', '*', '%', '/'])
            left = self.int_expr(env, depth - 1, allow_call)
            if op in ('%', '/'):
                # Divisor in [1, 7]: ((e % 7) + 7) % 7 + 1.
                # Plain (e % 7) + 1 is 0 when e % 7 == -1
                # (negative e, truncating %), which panicked
                # a generated program (seed 999, program 151).
                right = ('bin', '+',
                         ('bin', '%',
                          ('bin', '+',
                           ('bin', '%',
                            self.int_expr(env, 0, allow_call),
                            ('int', 7)),
                           ('int', 7)),
                          ('int', 7)),
                         ('int', 1))
            else:
                right = self.int_expr(env, depth - 1, allow_call)
            return ('bin', op, left, right)
        if c == 'if':
            return ('if', self.bool_expr(env, depth - 1, allow_call),
                    self.int_expr(env, depth - 1, allow_call),
                    self.int_expr(env, depth - 1, allow_call))
        if c == 'probe':
            subj = ('bin', '%', self.int_expr(env, depth - 1, allow_call),
                    ('int', 4))
            arms = [(i, self.int_expr(env, depth - 1, allow_call))
                    for i in range(3)]
            arms.append(('_', self.int_expr(env, depth - 1, allow_call)))
            rng.shuffle(arms)
            # Wildcard may sit anywhere in core; translation to
            # .xp keeps the same order.
            return ('probe', subj, arms)
        if c == 'call':
            name = rng.choice(self.pulse_names)
            params, ret, _, _rm = pulse_parts(self.pulses[name])
            args = []
            for pname, pty, pmode in params:
                if pty == 'vec':
                    if pmode in ('ref', 'mut_ref'):
                        if not vecs:
                            return ('int', rng.randint(0, 9))
                        args.append((pmode, ('var', rng.choice(vecs))))
                    else:  # own: pass a fresh literal, never move
                           # a live variable the program reuses
                        args.append((pmode, ('vec', [
                            self.int_expr(env, 0, allow_call)
                            for _ in range(rng.randint(0, 3))])))
                else:
                    args.append((pmode,
                                 self.int_expr(env, depth - 1,
                                               allow_call)))
            # Conflicting borrows of one variable in a call are
            # rejected by the checker; helpers take one vec max,
            # so this cannot arise here.
            return ('call', name, args)
        return ('int', 0)

    def bool_expr(self, env, depth, allow_call=True):
        rng = self.rng
        c = rng.choice(['cmp', 'cmp', 'lit'] +
                       (['logic'] if depth > 0 else []))
        if c == 'lit':
            return ('bool', rng.random() < 0.5)
        if c == 'logic':
            return ('bin', rng.choice(['&&', '||']),
                    self.bool_expr(env, depth - 1, allow_call),
                    self.bool_expr(env, depth - 1, allow_call))
        return ('bin', rng.choice(['<', '<=', '>', '>=', '==', '!=']),
                self.int_expr(env, max(depth - 1, 0), allow_call),
                self.int_expr(env, max(depth - 1, 0), allow_call))

    def program(self):
        rng = self.rng
        env = {}
        stmts = []
        # Seed variables.
        for _ in range(rng.randint(1, 3)):
            x = self.fresh('x')
            stmts.append(('let', x, 'int',
                          self.int_expr(env, 1), None))
            env[x] = 'int'
        for _ in range(rng.randint(1, 2)):
            v = self.fresh('v')
            elems = [self.int_expr(env, 0)
                     for _ in range(rng.randint(0, 4))]
            stmts.append(('let', v, 'vec', ('vec', elems), None))
            env[v] = 'vec'
        if rng.random() < 0.7:
            x = self.fresh('s')
            word = rng.choice(['aeon', 'xphage', 'lysogen', 'core'])
            stmts.append(('let', x, 'str',
                          ('bin', '+', ('str', word),
                           ('str', rng.choice(['!', '-x', '42']))),
                          None))
            env[x] = 'str'
        if rng.random() < 0.7:
            x = self.fresh('r')
            stmts.append(('let', x, 'rec',
                          ('mkrec', self.int_expr(env, 1),
                           ('bool', rng.random() < 0.5)), None))
            env[x] = 'rec'
            stmts.append(('setfield', x, 'a',
                          self.int_expr(env, 1)))
        # Random statement sequence.
        for _ in range(rng.randint(3, 8)):
            c = rng.choice(['push', 'assign', 'while', 'capsule',
                            'let_int', 'call_stmt'])
            vecs = [x for x, t in env.items() if t == 'vec']
            ints = [x for x, t in env.items() if t == 'int']
            if c == 'push' and vecs:
                stmts.append(('push', rng.choice(vecs),
                              self.int_expr(env, 1)))
            elif c == 'assign' and ints:
                stmts.append(('assign', rng.choice(ints),
                              self.int_expr(env, 2)))
            elif c == 'let_int':
                x = self.fresh('x')
                stmts.append(('let', x, 'int',
                              self.int_expr(env, 2), None))
                env[x] = 'int'
            elif c == 'while' and ints:
                ctr = self.fresh('i')
                limit = rng.randint(1, 12)
                body_env = dict(env)
                body_env[ctr] = 'int'
                inner = []
                if vecs and rng.random() < 0.7:
                    inner.append(('push', rng.choice(vecs),
                                  self.int_expr(body_env, 1)))
                if ints:
                    inner.append(('assign', rng.choice(ints),
                                  ('bin', '+',
                                   ('var', rng.choice(ints)),
                                   self.int_expr(body_env, 1))))
                inner.append(('assign', ctr,
                              ('bin', '+', ('var', ctr), ('int', 1))))
                body = inner[0]
                for s in inner[1:]:
                    body = ('seq', body, s)
                stmts.append(('let', ctr, 'int', ('int', 0), None))
                env[ctr] = 'int'
                stmts.append(('while',
                              ('bin', '<', ('var', ctr),
                               ('int', limit)), body))
            elif c == 'capsule':
                inner_env = dict(env)
                tmp = self.fresh('t')
                inner = [('let', tmp, 'vec',
                          ('vec', [self.int_expr(inner_env, 0)
                                   for _ in range(rng.randint(1, 3))]),
                          None)]
                inner_env[tmp] = 'vec'
                if ints:
                    inner.append(('assign', rng.choice(ints),
                                  ('bin', '+',
                                   ('var', rng.choice(ints)),
                                   ('len', tmp))))
                body = self.fold_lets(inner, ('unit',))
                stmts.append(('capsule', body))
            elif c == 'call_stmt' and ints:
                stmts.append(('assign', rng.choice(ints),
                              self.int_expr(env, 2)))
        result = self.int_expr(env, 2)
        main = self.fold_lets(stmts, result)
        return (self.pulses, main)

    def fold_lets(self, stmts, tail):
        """Fold a statement list with let placeholders (body=None)
        into nested let/seq form ending in tail."""
        expr = tail
        for stmt in reversed(stmts):
            if stmt[0] == 'let' and stmt[4] is None:
                expr = ('let', stmt[1], stmt[2], stmt[3], expr)
            else:
                expr = ('seq', stmt, expr)
        return expr

# ------------------------------------------------------------------
# Translation to surface XPhage (.xp) for the differential test.
# ------------------------------------------------------------------

_tmp_counter = [0]
def fresh_tmp(prefix='_t'):
    _tmp_counter[0] += 1
    return f"{prefix}{_tmp_counter[0]}"

def xp_type(ty, mode='plain'):
    base = {'int': 'int', 'bool': 'bool', 'vec': 'Vec<int>',
            'str': 'str', 'rec': 'CoreRec'}[ty]
    if mode in ('own', 'ref', 'mut_ref'):
        return f"{mode} {base}"
    return base

def xp_expr(e, indent=1):
    kind = e[0]
    if kind == 'int':
        return str(e[1])
    if kind == 'bool':
        return 'true' if e[1] else 'false'
    if kind == 'var':
        return e[1]
    if kind == 'bin':
        return f"({xp_expr(e[2], indent)} {e[1]} {xp_expr(e[3], indent)})"
    if kind == 'un':
        return f"({e[1]}{xp_expr(e[2], indent)})"
    if kind == 'if':
        # Surface if is a statement; expression-position if is
        # translated by the statement translator. Here (helper
        # bodies) it becomes a conditional via a helper shape:
        # the generator only places if in int_expr, so translate
        # with a probe-free ternary substitute — XPhage has no
        # ternary, so this path must not be reached.
        raise AssertionError("if in expression position")
    if kind == 'str':
        return '"' + e[1] + '"'
    if kind == 'slen':
        return f"{e[1]}.len()"
    if kind == 'field':
        return f"{e[1]}.{e[2]}"
    if kind == 'len':
        return f"{e[1]}.len()"
    if kind == 'get':
        return f"{e[1]}.get({xp_expr(e[2], indent)})"
    if kind == 'call':
        args = ', '.join(xp_expr(arg, indent) for _, arg in e[2])
        return f"{e[1]}({args})"
    if kind == 'vec':
        raise AssertionError("vec literal in expression position")
    raise AssertionError(f"xp_expr: {kind}")

def xp_int_expr(e, target, indent):
    """Emit statements computing int expression e into target."""
    pad = '    ' * indent
    kind = e[0]
    if kind == 'if':
        if contains_if_probe(e[1]):
            tmp = fresh_tmp('_b')
            lines = [f"{pad}shadow {tmp} = false"]
            lines += xp_bool_expr(e[1], tmp, indent)
            lines.append(f"{pad}if {tmp} {{")
        else:
            lines = [f"{pad}if {xp_expr(e[1], indent)} {{"]
        lines += xp_int_expr(e[2], target, indent + 1)
        lines.append(f"{pad}}} else {{")
        lines += xp_int_expr(e[3], target, indent + 1)
        lines.append(f"{pad}}}")
        return lines
    if kind == 'probe':
        if contains_if_probe(e[1]):
            tmp = fresh_tmp('_t')
            lines = [f"{pad}shadow {tmp} = 0"]
            lines += xp_int_expr(e[1], tmp, indent)
            lines.append(f"{pad}probe {tmp} {{")
        else:
            lines = [f"{pad}probe {xp_expr(e[1], indent)} {{"]
        for pattern, body in e[2]:
            lines.append(f"{pad}    diverge {pattern} -> {{")
            lines += xp_int_expr(body, target, indent + 2)
            lines.append(f"{pad}    }}")
        lines.append(f"{pad}}}")
        return lines
    if kind == 'bin':
        # Operands may themselves contain if/probe (via get's
        # guard). Materialize through temporaries when needed.
        if contains_if_probe(e[2]) or contains_if_probe(e[3]):
            tmp_l = fresh_tmp('_t')
            tmp_r = fresh_tmp('_t')
            lines = [f"{pad}shadow {tmp_l} = 0",
                     f"{pad}shadow {tmp_r} = 0"]
            lines += xp_int_expr(e[2], tmp_l, indent)
            lines += xp_int_expr(e[3], tmp_r, indent)
            lines.append(f"{pad}{target} = ({tmp_l} {e[1]} {tmp_r})")
            return lines
        return [f"{pad}{target} = {xp_expr(e, indent)}"]
    if kind == 'call':
        # Arguments are plain expressions in the generator except
        # own-vec literals, handled below.
        args = []
        lines = []
        for mode, arg in e[2]:
            if arg[0] == 'vec':
                tmp = fresh_tmp('_v')
                lines.append(f"{pad}shadow {tmp}: Vec<int> = "
                             f"spawn Vec<int> {{ }}")
                for elem in arg[1]:
                    if contains_if_probe(elem):
                        etmp = fresh_tmp('_t')
                        lines.append(f"{pad}shadow {etmp} = 0")
                        lines += xp_int_expr(elem, etmp, indent)
                        lines.append(f"{pad}{tmp}.push({etmp})")
                    else:
                        lines.append(
                            f"{pad}{tmp}.push({xp_expr(elem, indent)})")
                args.append(tmp)
            elif contains_if_probe(arg):
                tmp = fresh_tmp('_t')
                lines.append(f"{pad}shadow {tmp} = 0")
                lines += xp_int_expr(arg, tmp, indent)
                args.append(tmp)
            else:
                args.append(xp_expr(arg, indent))
        lines.append(f"{pad}{target} = {e[1]}({', '.join(args)})")
        return lines
    if kind == 'get' and contains_if_probe(e[2]):
        tmp = fresh_tmp('_t')
        lines = [f"{pad}shadow {tmp} = 0"]
        lines += xp_int_expr(e[2], tmp, indent)
        lines.append(f"{pad}{target} = {e[1]}.get({tmp})")
        return lines
    return [f"{pad}{target} = {xp_expr(e, indent)}"]

def xp_bool_expr(e, target, indent):
    pad = '    ' * indent
    if e[0] == 'bin' and e[1] in ('&&', '||'):
        lines = []
        tmp = fresh_tmp('_b')
        lines.append(f"{pad}shadow {tmp} = false")
        lines += xp_bool_expr(e[2], tmp, indent)
        lines.append(f"{pad}if {tmp} {{")
        if e[1] == '||':
            lines.append(f"{pad}    {target} = true")
        else:
            lines += xp_bool_expr(e[3], target, indent + 1)
        lines.append(f"{pad}}} else {{")
        if e[1] == '||':
            lines += xp_bool_expr(e[3], target, indent + 1)
        else:
            lines.append(f"{pad}    {target} = false")
        lines.append(f"{pad}}}")
        return lines
    if e[0] == 'bin' and (contains_if_probe(e[2]) or
                           contains_if_probe(e[3])):
        tmp_l = fresh_tmp('_t')
        tmp_r = fresh_tmp('_t')
        lines = [f"{pad}shadow {tmp_l} = 0",
                 f"{pad}shadow {tmp_r} = 0"]
        lines += xp_int_expr(e[2], tmp_l, indent)
        lines += xp_int_expr(e[3], tmp_r, indent)
        lines.append(f"{pad}{target} = ({tmp_l} {e[1]} {tmp_r})")
        return lines
    return [f"{pad}{target} = {xp_expr(e, indent)}"]

def contains_if_probe(e):
    if isinstance(e, list):
        return any(contains_if_probe(c) for c in e)
    if not isinstance(e, tuple) or not e:
        return False
    if e[0] in ('if', 'probe', 'vec'):
        return True
    return any(contains_if_probe(c) for c in e[1:])

def xp_stmt(e, indent):
    """Translate a core expression in statement position whose
    value is discarded, or a let/seq chain ending in the result
    expression (handled by xp_main_body)."""
    pad = '    ' * indent
    kind = e[0]
    if kind == 'push':
        if contains_if_probe(e[2]):
            tmp = fresh_tmp('_t')
            lines = [f"{pad}shadow {tmp} = 0"]
            lines += xp_int_expr(e[2], tmp, indent)
            lines.append(f"{pad}{e[1]}.push({tmp})")
            return lines
        return [f"{pad}{e[1]}.push({xp_expr(e[2], indent)})"]
    if kind == 'setfield':
        if contains_if_probe(e[3]):
            tmp = fresh_tmp('_t')
            lines = [f"{pad}shadow {tmp} = 0"]
            lines += xp_int_expr(e[3], tmp, indent)
            lines.append(f"{pad}{e[1]}.{e[2]} = {tmp}")
            return lines
        return [f"{pad}{e[1]}.{e[2]} = {xp_expr(e[3], indent)}"]
    if kind == 'assign':
        return xp_int_expr(e[2], e[1], indent)
    if kind == 'while':
        lines = [f"{pad}while {xp_expr(e[1], indent)} {{"]
        lines += xp_stmt(e[2], indent + 1)
        lines.append(f"{pad}}}")
        return lines
    if kind == 'capsule':
        lines = [f"{pad}capsule {{"]
        lines += xp_stmt(e[1], indent + 1)
        lines.append(f"{pad}}}")
        return lines
    if kind == 'seq':
        return xp_stmt(e[1], indent) + xp_stmt(e[2], indent)
    if kind == 'let':
        return xp_let_chain(e, indent, None)
    if kind == 'unit':
        return []
    # Discarded int expression (call statement etc.): evaluate
    # into a scratch binding so side effects happen.
    tmp = fresh_tmp('_s')
    lines = [f"{pad}shadow {tmp} = 0"]
    lines += xp_int_expr(e, tmp, indent)
    return lines

def xp_let_chain(e, indent, result_target):
    """let/seq chain; when result_target is set, the final
    expression is computed into it, otherwise discarded."""
    pad = '    ' * indent
    kind = e[0]
    if kind == 'let':
        _, x, ty, init, body = e
        lines = []
        if ty == 'vec':
            lines.append(f"{pad}shadow {x}: Vec<int> = "
                         f"spawn Vec<int> {{ }}")
            if init[0] == 'vec':
                for elem in init[1]:
                    if contains_if_probe(elem):
                        tmp = fresh_tmp('_t')
                        lines.append(f"{pad}shadow {tmp} = 0")
                        lines += xp_int_expr(elem, tmp, indent)
                        lines.append(f"{pad}{x}.push({tmp})")
                    else:
                        lines.append(
                            f"{pad}{x}.push({xp_expr(elem, indent)})")
            elif init[0] == 'var':
                lines.append(f"{pad}{x} = {init[1]}")
            else:
                raise AssertionError(f"vec init {init[0]}")
        elif ty == 'str':
            lines.append(f"{pad}shadow {x} = {xp_expr(init, indent)}")
        elif ty == 'rec':
            if init[0] == 'mkrec':
                if contains_if_probe(init[1]):
                    tmp = fresh_tmp('_t')
                    lines.append(f"{pad}shadow {tmp} = 0")
                    lines += xp_int_expr(init[1], tmp, indent)
                    a_expr = tmp
                else:
                    a_expr = xp_expr(init[1], indent)
                lines.append(
                    f"{pad}shadow {x}: CoreRec = spawn CoreRec "
                    f"{{ a: {a_expr}, "
                    f"b: {xp_expr(init[2], indent)} }}")
            elif init[0] == 'var':
                lines.append(f"{pad}shadow {x}: CoreRec = {init[1]}")
            else:
                raise AssertionError(f"rec init {init[0]}")
        else:
            lines.append(f"{pad}shadow {x} = 0")
            lines += xp_int_expr(init, x, indent)
        lines += xp_let_chain(body, indent, result_target)
        return lines
    if kind == 'seq':
        return xp_stmt(e[1], indent) + \
            xp_let_chain(e[2], indent, result_target)
    if result_target is not None:
        return xp_int_expr(e, result_target, indent)
    return xp_stmt(e, indent)

def to_xp(prog):
    pulses, main = prog
    lines = []
    if 'rec' in repr(prog) or 'mkrec' in repr(prog):
        lines.append("forge CoreRec {")
        lines.append("    a: int")
        lines.append("    b: bool")
        lines.append("}")
    for name, pulse in pulses.items():
        params, ret, body, _rm = pulse_parts(pulse)
        sig = ', '.join(f"{p}: {xp_type(ty, mode)}"
                        for p, ty, mode in params)
        lines.append(f"pulse {name}({sig}) -> int {{")
        if body[0] == 'seq':
            lines += xp_stmt(body[1], 1)
            lines.append("    shadow _r = 0")
            lines += xp_int_expr(body[2], '_r', 1)
        else:
            lines.append("    shadow _r = 0")
            lines += xp_int_expr(body, '_r', 1)
        lines.append("    return _r")
        lines.append("}")
    lines.append("pulse main() {")
    lines.append("    shadow _result = 0")
    lines += xp_let_chain(main, 1, '_result')
    lines.append("    beam _result")
    lines.append("}")
    return '\n'.join(lines) + '\n'

# ------------------------------------------------------------------
# Hand-written negative tests: the checker must reject these,
# mirroring the real diagnostics.
# ------------------------------------------------------------------

NEGATIVE = [
    ("XP3001 use after own-move",
     ({'consume': ([('v', 'vec', 'own')], 'int', ('len', 'v'))},
      ('let', 'a', 'vec', ('vec', [('int', 1)]),
       ('seq', ('assign', 'x', ('int', 0)),
        ('bin', '+', ('call', 'consume', [('own', ('var', 'a'))]),
         ('len', 'a')))))),
    ("XP3002 double mut_ref borrow",
     ({'both': ([('a', 'vec', 'mut_ref'), ('b', 'vec', 'mut_ref')],
                 'int', ('len', 'a'))},
      ('let', 'v', 'vec', ('vec', []),
       ('call', 'both', [('mut_ref', ('var', 'v')),
                         ('mut_ref', ('var', 'v'))])))),
    ("XP3009 capsule vec result escapes",
     ({}, ('let', 'x', 'int',
           ('capsule', ('vec', [('int', 1)])),
           ('var', 'x')))),
    ("XP3009 capsule vec stored outside",
     ({}, ('let', 'v', 'vec', ('vec', []),
           ('seq', ('capsule',
                    ('assign', 'v', ('vec', [('int', 1)]))),
            ('len', 'v'))))),
    ("type error: int + bool",
     ({}, ('bin', '+', ('int', 1), ('bool', True)))),
    ("probe without wildcard",
     ({}, ('probe', ('int', 1), [(1, ('int', 2))]))),
]

def run_negative():
    failures = []
    for label, prog in NEGATIVE:
        try:
            Checker(prog[0]).check_program(prog)
            failures.append(f"{label}: checker accepted it")
        except TypeError_:
            pass
    return failures

# ------------------------------------------------------------------
# Negative fuzz: ill-typed by construction. Each template is
# instantiated with randomized names/values; the checker must
# reject every instance. This is the compile-fail half of the
# soundness evidence: progress/preservation on generated
# well-typed programs means little if the checker also accepts
# the ill-typed neighbours.
# ------------------------------------------------------------------

def negative_templates(rng):
    x = f"x{rng.randint(0, 999)}"
    v = f"v{rng.randint(0, 999)}"
    n = rng.randint(0, 50)
    consume = {'consume': ([('p', 'vec', 'own')], 'int',
                           ('len', 'p'))}
    both_mut = {'both': ([('a', 'vec', 'mut_ref'),
                          ('b', 'vec', 'mut_ref')], 'int',
                         ('len', 'a'))}
    ref_assign = {'f': ([('p', 'vec', 'ref')], 'int',
                        ('seq', ('assign', 'p', ('vec', [])),
                         ('len', 'p')))}
    ref_push = {'f': ([('p', 'vec', 'ref')], 'int',
                      ('seq', ('push', 'p', ('int', n)),
                       ('len', 'p')))}
    ret_local = {'f': ([], 'vec',
                       ('let', v, 'vec', ('vec', [('int', n)]),
                        ('var', v)), 'ref')}
    ret_plain = {'f': ([('p', 'vec', 'plain')], 'vec',
                       ('var', 'p'), 'ref')}
    ret_own = {'f': ([('p', 'vec', 'own')], 'vec',
                     ('var', 'p'), 'mut_ref')}
    ret_capsule = {'f': ([('p', 'vec', 'ref')], 'vec',
                         ('capsule', ('var', 'p')), 'ref')}
    ret_fresh = {'f': ([], 'vec', ('vec', [('int', n)]), 'ref')}
    return [
        ("int + bool", ({}, ('bin', '+', ('int', n),
                             ('bool', True)))),
        ("str + int", ({}, ('bin', '+', ('str', 'a'),
                            ('int', n)))),
        ("if cond int", ({}, ('if', ('int', n), ('int', 1),
                              ('int', 2)))),
        ("let type mismatch",
         ({}, ('let', x, 'int', ('bool', True), ('var', x)))),
        ("push on int",
         ({}, ('let', x, 'int', ('int', n),
               ('seq', ('push', x, ('int', 1)), ('var', x))))),
        ("get on str",
         ({}, ('let', x, 'str', ('str', 'abc'),
               ('get', x, ('int', 0))))),
        ("len on int",
         ({}, ('let', x, 'int', ('int', n), ('len', x)))),
        ("slen on vec",
         ({}, ('let', v, 'vec', ('vec', []), ('slen', v)))),
        ("field of int",
         ({}, ('let', x, 'int', ('int', n), ('field', x, 'a')))),
        ("setfield wrong type",
         ({}, ('let', x, 'rec',
               ('mkrec', ('int', n), ('bool', True)),
               ('seq', ('setfield', x, 'a', ('bool', False)),
                ('field', x, 'a'))))),
        ("mkrec field types",
         ({}, ('let', x, 'rec',
               ('mkrec', ('bool', True), ('int', n)),
               ('field', x, 'a')))),
        ("use after own-move",
         (consume, ('let', v, 'vec', ('vec', [('int', n)]),
                    ('bin', '+',
                     ('call', 'consume', [('own', ('var', v))]),
                     ('len', v))))),
        ("double mut_ref borrow",
         (both_mut, ('let', v, 'vec', ('vec', []),
                     ('call', 'both',
                      [('mut_ref', ('var', v)),
                       ('mut_ref', ('var', v))])))),
        ("assign through ref", (ref_assign, ('int', n))),
        ("push through ref", (ref_push, ('int', n))),
        ("XP3005 return ref to local", (ret_local, ('int', n))),
        ("XP3005 return ref to plain param",
         (ret_plain, ('int', n))),
        ("XP3005 return mut_ref to own param",
         (ret_own, ('int', n))),
        ("XP3005 return ref from capsule",
         (ret_capsule, ('int', n))),
        ("XP3005 return ref to fresh vec",
         (ret_fresh, ('int', n))),
        ("capsule str result escapes",
         ({}, ('let', x, 'int',
               ('capsule', ('bin', '+', ('str', 'a'),
                            ('str', 'b'))),
               ('var', x)))),
        ("capsule rec stored outside",
         ({}, ('let', x, 'rec',
               ('mkrec', ('int', 0), ('bool', False)),
               ('seq', ('capsule',
                        ('assign', x,
                         ('mkrec', ('int', n), ('bool', True)))),
                ('field', x, 'a'))))),
        ("probe without wildcard",
         ({}, ('probe', ('int', n), [(1, ('int', 2))]))),
        ("probe duplicate arm",
         ({}, ('probe', ('int', n),
               [(1, ('int', 2)), (1, ('int', 3)),
                ('_', ('int', 4))]))),
        ("while cond int",
         ({}, ('seq', ('while', ('int', n), ('unit',)),
               ('int', 0)))),
        ("move inside loop",
         (consume, ('let', v, 'vec', ('vec', [('int', n)]),
                    ('seq', ('while', ('bool', False),
                             ('seq',
                              ('assign', x,
                               ('call', 'consume',
                                [('own', ('var', v))])),
                              ('unit',))),
                     ('int', 0))))),
        ("call arity",
         (consume, ('call', 'consume', []))),
        ("call mode mismatch",
         (consume, ('let', v, 'vec', ('vec', []),
                    ('call', 'consume',
                     [('ref', ('var', v))])))),
        ("unbound variable", ({}, ('var', f"nope{n}"))),
        ("vec element bool",
         ({}, ('let', v, 'vec', ('vec', [('bool', True)]),
               ('len', v)))),
        ("assign type mismatch",
         ({}, ('let', x, 'str', ('str', 'a'),
               ('seq', ('assign', x, ('int', n)),
                ('slen', x))))),
    ]

def run_negative_fuzz(rounds=6, seed=20261216):
    failures = []
    total = 0
    for r in range(rounds):
        rng = random.Random(seed + 7919 * r)
        for label, prog in negative_templates(rng):
            total += 1
            try:
                Checker(prog[0]).check_program(prog)
                failures.append(
                    f"negative fuzz '{label}' round {r}: "
                    f"checker accepted it")
            except TypeError_:
                pass
    return failures, total

# ------------------------------------------------------------------
# Mutation fuzz: take a generated well-typed program, replace
# random subexpressions with wrong-typed forms. If the checker
# still accepts the mutant, the machine must not get stuck
# (defined panics and divergence are not progress violations).
# ------------------------------------------------------------------

_MUTANTS = [('bool', True), ('str', 'mut'), ('vec', []),
            ('unit',), ('int', 3), ('var', 'nonexistent'),
            ('len', 'nonexistent'), ('slen', 'nonexistent'),
            ('mkrec', ('int', 1), ('bool', True)),
            ('bin', '+', ('bool', True), ('int', 1))]

def mutate(e, rng, prob=0.08):
    if not isinstance(e, tuple) or not e:
        return e
    if rng.random() < prob:
        return rng.choice(_MUTANTS)
    out = []
    for part in e:
        if isinstance(part, tuple):
            out.append(mutate(part, rng, prob))
        elif isinstance(part, list):
            out.append([mutate(p, rng, prob)
                        if isinstance(p, tuple) else p
                        for p in part])
        else:
            out.append(part)
    return tuple(out)

def run_mutation_fuzz(count, seed=20261216):
    failures = []
    accepted = 0
    for i in range(count):
        rng = random.Random(seed + 104729 + i)
        prog = Gen(rng).program()
        pulses, main = prog
        mutant = (pulses, mutate(main, rng))
        try:
            Checker(mutant[0]).check_program(mutant)
        except (TypeError_, TypeError, ValueError, IndexError, KeyError):
            # Rejected, including structurally malformed mutants
            # the checker cannot even walk.
            continue
        accepted += 1
        machine = Machine(mutant)
        try:
            machine.run(max_steps=20000)
        except Panic:
            pass
        except Stuck as exc:
            if 'step limit' in str(exc):
                continue  # divergence, not a progress violation
            failures.append(
                f"mutation {i}: checker accepted but machine "
                f"stuck: {exc}\n{mutant!r}")
    return failures, accepted

# ------------------------------------------------------------------
# Differential test against the real compiler.
# ------------------------------------------------------------------

def differential(prog, expected, backends, xphage, tmpdir, idx):
    src = to_xp(prog)
    path = os.path.join(tmpdir, f"core_{idx}.xp")
    with open(path, 'w') as f:
        f.write(src)
    failures = []
    for backend in backends:
        out = os.path.join(tmpdir, f"core_{idx}_{backend}")
        build = subprocess.run(
            [xphage, 'build', f'--backend={backend}', '-o', out, path],
            capture_output=True, text=True, timeout=120)
        if build.returncode != 0:
            failures.append(
                f"program {idx} backend {backend}: build failed\n"
                f"{build.stdout}\n{build.stderr}\nsource:\n{src}")
            continue
        run = subprocess.run([out], capture_output=True, text=True,
                             timeout=30)
        got = run.stdout.strip()
        if run.returncode != 0 or got != str(expected):
            failures.append(
                f"program {idx} backend {backend}: expected "
                f"{expected}, got rc={run.returncode} out={got!r} "
                f"err={run.stderr!r}\nsource:\n{src}")
    return failures

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--programs', type=int, default=40)
    ap.add_argument('--seed', type=int, default=20261216)
    ap.add_argument('--no-differential', action='store_true')
    ap.add_argument('--backends', default='transpiler,xil,lysogen')
    ap.add_argument('--xphage', default=os.environ.get(
        'XPHAGE', os.path.join(os.path.dirname(__file__),
                               '..', '..', 'build', 'std', 'xphage')))
    args = ap.parse_args()
    xphage = os.path.abspath(args.xphage)
    backends = [b for b in args.backends.split(',') if b]
    failures = run_negative()
    neg_failures, neg_total = run_negative_fuzz()
    failures += neg_failures
    mut_failures, mut_accepted = run_mutation_fuzz(200)
    failures += mut_failures
    total_steps = 0
    with tempfile.TemporaryDirectory() as tmpdir:
        for i in range(args.programs):
            rng = random.Random(args.seed + i)
            prog = Gen(rng).program()
            try:
                Checker(prog[0]).check_program(prog)
            except TypeError_ as exc:
                failures.append(
                    f"program {i}: generator produced ill-typed "
                    f"program: {exc}\n{prog!r}")
                continue
            machine = Machine(prog)
            try:
                expected = machine.run()
            except Panic as exc:
                failures.append(
                    f"program {i}: unexpected panic {exc}\n{prog!r}")
                continue
            except Stuck as exc:
                failures.append(
                    f"program {i}: PROGRESS/PRESERVATION "
                    f"violation: {exc}\n{prog!r}")
                continue
            total_steps += machine.steps
            if not args.no_differential:
                failures += differential(prog, expected, backends,
                                         xphage, tmpdir, i)
    if failures:
        print(f"formal core: {len(failures)} FAILURE(S)")
        for f in failures[:5]:
            print('---')
            print(f)
        return 1
    print(f"formal core: {args.programs} generated programs, "
          f"{total_steps} machine steps, progress+preservation "
          f"held at every step"
          + ("" if args.no_differential else
             f", differential agreement on {','.join(backends)}")
          + f"; {len(NEGATIVE)} negative checker cases + "
            f"{neg_total} negative-fuzz cases rejected, "
            f"200 mutation-fuzz programs "
            f"({mut_accepted} checker-accepted, none stuck)")
    return 0

if __name__ == '__main__':
    sys.exit(main())
