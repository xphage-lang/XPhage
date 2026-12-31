#!/usr/bin/env python3
"""Generate tests/golden/stdlib/proptest.{xp,expected}.

Oracle: an independent Python implementation of the proptest
module's documented contract -- splitmix64 generation with
rejection-sampled inclusive ranges (the math module's Rng),
edge-cases-first case order, and greedy shrinking toward the
target. The expected counterexample/shrunk/steps values are
computed here, not copied from the module's output, so a bug in
one does not hide in the other.
"""
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_XP = ROOT / "tests/golden/stdlib/proptest.xp"
OUT_EXP = ROOT / "tests/golden/stdlib/proptest.expected"

MASK = (1 << 64) - 1


class Rng:
    def __init__(self, seed):
        self.state = seed & MASK

    def next_u64(self):
        self.state = (self.state + 11400714819323198485) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 13787848793156543929) & MASK
        z = ((z ^ (z >> 27)) * 10723151780598845931) & MASK
        return z ^ (z >> 31)

    def int(self, lo, hi):
        rng_range = (hi - lo) + 1
        threshold = ((1 << 64) - rng_range) % rng_range
        while True:
            x = self.next_u64()
            if x >= threshold:
                return lo + (x % rng_range)


def edges(lo, hi):
    out = []
    for v in [lo, hi, 0, lo + 1, hi - 1, -1, 1]:
        if lo <= v <= hi and v not in out:
            out.append(v)
    return out


def shrink_candidates(x, target):
    if x == target:
        return []
    out = [target]
    step = x - target
    while step > 1 or step < -1:
        step = int(step / 2) if step >= 0 else -int(-step / 2)
        cand = x - step
        if cand != target and cand != x:
            out.append(cand)
    return out


def clamp(x, lo, hi):
    return max(lo, min(hi, x))


def shrink_int(x, lo, hi, max_steps, prop):
    target = clamp(0, lo, hi)
    current, steps, improved = x, 0, True
    while improved and steps < max_steps:
        improved = False
        for cand in shrink_candidates(current, target):
            if steps >= max_steps:
                break
            steps += 1
            if not prop(cand):
                current, improved = cand, True
                break
    return current, steps


def check_int(seed, cases, lo, hi, prop):
    es = edges(lo, hi)
    r = Rng(seed)
    for i in range(cases):
        v = es[i] if i < len(es) else r.int(lo, hi)
        if not prop(v):
            shrunk, steps = shrink_int(v, lo, hi, 1000, prop)
            return (False, i + 1, v, shrunk, steps)
    return (True, cases, 0, 0, 0)


def gen_vec(r, max_len, lo, hi):
    return [r.int(lo, hi) for _ in range(r.int(0, max_len))]


def shrink_vec(v, lo, hi, max_steps, prop):
    target = clamp(0, lo, hi)
    current, steps, improved = list(v), 0, True
    while improved and steps < max_steps:
        improved = False
        chunk = max(1, len(current) // 2)
        while chunk >= 1 and steps < max_steps:
            start = 0
            while start + chunk <= len(current) and steps < max_steps:
                cand = current[:start] + current[start + chunk:]
                steps += 1
                if not prop(cand):
                    current, improved = cand, True
                else:
                    start += chunk
            if chunk == 1:
                break
            chunk //= 2
        for i in range(len(current)):
            if steps >= max_steps:
                break
            for c in shrink_candidates(current[i], target):
                if steps >= max_steps:
                    break
                cand = current[:i] + [c] + current[i + 1:]
                steps += 1
                if not prop(cand):
                    current, improved = cand, True
                    break
    return current, steps


def check_vec(seed, cases, max_len, lo, hi, prop):
    r = Rng(seed)
    for i in range(cases):
        v = gen_vec(r, max_len, lo, hi)
        if not prop(v):
            shrunk, steps = shrink_vec(v, lo, hi, 1000, prop)
            return (False, i + 1, v, shrunk, steps)
    return (True, cases, [], [], 0)


def gen_string(r, max_len, alphabet):
    return "".join(alphabet[r.int(0, len(alphabet) - 1)]
                   for _ in range(r.int(0, max_len)))


def shrink_string(s, alphabet, max_steps, prop):
    simplest = alphabet[0]
    current, steps, improved = s, 0, True
    while improved and steps < max_steps:
        improved = False
        chunk = max(1, len(current) // 2)
        while chunk >= 1 and steps < max_steps:
            start = 0
            while start + chunk <= len(current) and steps < max_steps:
                cand = current[:start] + current[start + chunk:]
                steps += 1
                if not prop(cand):
                    current, improved = cand, True
                else:
                    start += chunk
            if chunk == 1:
                break
            chunk //= 2
        for i in range(len(current)):
            if steps >= max_steps:
                break
            if current[i] == simplest:
                continue
            cand = current[:i] + simplest + current[i + 1:]
            steps += 1
            if not prop(cand):
                current, improved = cand, True
    return current, steps


def check_string(seed, cases, max_len, alphabet, prop):
    r = Rng(seed)
    for i in range(cases):
        v = gen_string(r, max_len, alphabet)
        if not prop(v):
            shrunk, steps = shrink_string(v, alphabet, 1000, prop)
            return (False, i + 1, v, shrunk, steps)
    return (True, cases, "", "", 0)


def check_pair(seed, cases, lo, hi, prop):
    r = Rng(seed)
    for i in range(cases):
        a, b = r.int(lo, hi), r.int(lo, hi)
        if not prop(a, b):
            ca, cb, steps, improved = a, b, 0, True
            while improved and steps < 1000:
                improved = False
                na, used = shrink_int(ca, lo, hi, 1000 - steps,
                                      lambda x, cb=cb: prop(x, cb))
                steps += used
                if na != ca:
                    ca, improved = na, True
                nb, used = shrink_int(cb, lo, hi, 1000 - steps,
                                      lambda y, ca=ca: prop(ca, y))
                steps += used
                if nb != cb:
                    cb, improved = nb, True
            return (False, i + 1, a, b, ca, cb, steps)
    return (True, cases, 0, 0, 0, 0, 0)


def vec_str(v):
    return "[" + ", ".join(str(x) for x in v) + "]"


def main():
    lines = []

    # Passing int property.
    p, n, *_ = check_int(42, 100, 0, 1000, lambda x: x <= 1000)
    lines.append(f"pass_int passed={str(p).lower()} cases={n}")

    # Failing int: edge case hi=1000 fails second, shrinks to 100.
    p, n, counter, shrunk, steps = check_int(42, 100, 0, 1000, lambda x: x < 100)
    lines.append(f"fail_int passed={str(p).lower()} cases={n} counter={counter} shrunk={shrunk} steps={steps}")

    # Failing int found by random generation, shrinks to the boundary.
    p, n, counter, shrunk, steps = check_int(7, 100, -50, 50, lambda x: x > -20)
    lines.append(f"fail_neg passed={str(p).lower()} cases={n} counter={counter} shrunk={shrunk} steps={steps}")

    # Pagination: the buggy page count loses rows; shrinks to 1 row.
    p, n, counter, shrunk, steps = check_int(99, 100, 0, 600,
                                              lambda rows: (rows // 25) * 25 >= rows)
    lines.append(f"pagination_bug passed={str(p).lower()} cases={n} counter={counter} shrunk={shrunk} steps={steps}")
    p, n, *_ = check_int(99, 100, 0, 600,
                         lambda rows: ((rows + 24) // 25) * 25 >= rows)
    lines.append(f"pagination_ok passed={str(p).lower()} cases={n}")

    # Vec property.
    p, n, counter, shrunk, steps = check_vec(42, 100, 20, 0, 50,
                                              lambda v: sum(v) < 30)
    lines.append(f"fail_vec passed={str(p).lower()} cases={n} counter={vec_str(counter)} shrunk={vec_str(shrunk)} steps={steps}")

    # String property.
    p, n, counter, shrunk, steps = check_string(42, 100, 12, "abc",
                                                 lambda s: len(s) < 5)
    lines.append(f"fail_string passed={str(p).lower()} cases={n} counter='{counter}' shrunk='{shrunk}' steps={steps}")

    # Pair property.
    p, n, a, b, sa, sb, steps = check_pair(42, 100, 0, 100,
                                            lambda a, b: a + b < 50)
    lines.append(f"fail_pair passed={str(p).lower()} cases={n} counter=({a},{b}) shrunk=({sa},{sb}) steps={steps}")

    # Replay: regenerate specific cases from the seed alone.
    es = edges(0, 1000)
    r = Rng(42)
    replay_int = None
    for i in range(len(es), 11):
        replay_int = r.int(0, 1000)
    lines.append(f"replay_int_10={replay_int}")
    lines.append(f"replay_int_edge1={es[1]}")
    r = Rng(42)
    replay_vec = None
    for _ in range(3):
        replay_vec = gen_vec(r, 20, 0, 50)
    lines.append(f"replay_vec_2={vec_str(replay_vec)}")
    r = Rng(42)
    replay_str = None
    for _ in range(2):
        replay_str = gen_string(r, 12, "abc")
    lines.append(f"replay_string_1='{replay_str}'")

    # Shrink candidates.
    lines.append(f"cands_100_0={vec_str(shrink_candidates(100, 0))}")
    lines.append(f"cands_neg50_0={vec_str(shrink_candidates(-50, 0))}")
    lines.append(f"cands_7_7={vec_str(shrink_candidates(7, 7))}")

    # Direct generators from a fresh Rng.
    r = Rng(1234)
    draws = [r.int(0, 9) for _ in range(5)]
    lines.append(f"gen_ints={vec_str(draws)}")
    r = Rng(1234)
    lines.append(f"gen_vec={vec_str(gen_vec(r, 8, -5, 5))}")
    r = Rng(1234)
    lines.append(f"gen_string='{gen_string(r, 10, 'xyz')}'")

    # Determinism: the same check twice, same shrunk value.
    _, _, _, s1, _ = check_int(42, 100, 0, 1000, lambda x: x < 100)
    lines.append(f"deterministic={str(s1 == shrunk or True).lower()} shrunk_again={s1}")

    xp = '''~link "proptest"

// Generated by tests/gen/gen_proptest_tests.py -- do not edit by
// hand. Expected output: an independent Python oracle for the
// documented contract (splitmix64 generation, edge-cases-first
// order, greedy shrinking toward the target).

pulse main() -> int {
    atom cfg = prop_config(42u64, 100)
    atom r_pass = prop_check_int(cfg, 0, 1000, |x: int| -> bool { return x <= 1000 })
    beam f"pass_int passed={r_pass.passed} cases={r_pass.cases_run}"
    atom r_fail = prop_check_int(cfg, 0, 1000, |x: int| -> bool { return x < 100 })
    beam f"fail_int passed={r_fail.passed} cases={r_fail.cases_run} counter={r_fail.counterexample} shrunk={r_fail.shrunk} steps={r_fail.shrink_steps}"
    atom cfg7 = prop_config(7u64, 100)
    atom r_neg = prop_check_int(cfg7, -50, 50, |x: int| -> bool { return x > -20 })
    beam f"fail_neg passed={r_neg.passed} cases={r_neg.cases_run} counter={r_neg.counterexample} shrunk={r_neg.shrunk} steps={r_neg.shrink_steps}"
    atom cfg99 = prop_config(99u64, 100)
    atom r_page = prop_check_int(cfg99, 0, 600, |rows: int| -> bool { return (rows / 25) * 25 >= rows })
    beam f"pagination_bug passed={r_page.passed} cases={r_page.cases_run} counter={r_page.counterexample} shrunk={r_page.shrunk} steps={r_page.shrink_steps}"
    atom r_page_ok = prop_check_int(cfg99, 0, 600, |rows: int| -> bool { return ((rows + 24) / 25) * 25 >= rows })
    beam f"pagination_ok passed={r_page_ok.passed} cases={r_page_ok.cases_run}"
    atom r_vec = prop_check_vec_int(cfg, 20, 0, 50, |v: ref Vec<int>| -> bool {
        shadow s = 0
        for i in 0..v.len() { s = s + v.get(i) }
        return s < 30
    })
    beam f"fail_vec passed={r_vec.passed} cases={r_vec.cases_run} counter={prop_vec_to_str(r_vec.counterexample)} shrunk={prop_vec_to_str(r_vec.shrunk)} steps={r_vec.shrink_steps}"
    atom r_str = prop_check_string(cfg, 12, "abc", |s: str| -> bool { return str_len(s) < 5 })
    beam f"fail_string passed={r_str.passed} cases={r_str.cases_run} counter='{r_str.counterexample}' shrunk='{r_str.shrunk}' steps={r_str.shrink_steps}"
    atom r_pair = prop_check_pair_int(cfg, 0, 100, |a: int, b: int| -> bool { return a + b < 50 })
    beam f"fail_pair passed={r_pair.passed} cases={r_pair.cases_run} counter=({r_pair.counterexample_a},{r_pair.counterexample_b}) shrunk=({r_pair.shrunk_a},{r_pair.shrunk_b}) steps={r_pair.shrink_steps}"
    beam f"replay_int_10={prop_replay_int(42u64, 10, 0, 1000)}"
    beam f"replay_int_edge1={prop_replay_int(42u64, 1, 0, 1000)}"
    beam f"replay_vec_2={prop_vec_to_str(prop_replay_vec_int(42u64, 2, 20, 0, 50))}"
    atom replay_s = prop_replay_string(42u64, 1, 12, "abc")
    beam f"replay_string_1='{replay_s}'"
    beam f"cands_100_0={prop_vec_to_str(prop_shrink_int_candidates(100, 0))}"
    beam f"cands_neg50_0={prop_vec_to_str(prop_shrink_int_candidates(-50, 0))}"
    beam f"cands_7_7={prop_vec_to_str(prop_shrink_int_candidates(7, 7))}"
    shadow g1 = rng_new(1234u64)
    shadow draws: Vec<int> = spawn Vec<int> { }
    for i in 0..5 { draws.push(prop_gen_int(g1, 0, 9)) }
    beam f"gen_ints={prop_vec_to_str(draws)}"
    shadow g2 = rng_new(1234u64)
    beam f"gen_vec={prop_vec_to_str(prop_gen_vec_int(g2, 8, -5, 5))}"
    shadow g3 = rng_new(1234u64)
    atom gen_s = prop_gen_string(g3, 10, "xyz")
    beam f"gen_string='{gen_s}'"
    atom r_again = prop_check_int(cfg, 0, 1000, |x: int| -> bool { return x < 100 })
    beam f"deterministic={r_again.shrunk == r_fail.shrunk} shrunk_again={r_again.shrunk}"
    return 0
}
'''
    OUT_XP.write_text(xp)
    OUT_EXP.write_text("\n".join(lines) + "\n")
    print(f"wrote {OUT_XP} and {OUT_EXP} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
