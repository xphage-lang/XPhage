#!/usr/bin/env bash
# ============================================================
# XPhage Golden Test Suite
# Verifies: single-file .xp / Tri-Modular / Mixed combos
# all produce IDENTICAL output. Declaration order independence.
# AeonCoreX Lab
# ============================================================
XPHAGE="${XPHAGE:-/tmp/xphage2}"
DIR="$(cd "$(dirname "$0")" && pwd)"
PASS=0; FAIL=0
G="\033[1;32m"; R="\033[1;31m"; Y="\033[1;33m"; C="\033[1;36m"; X="\033[0m"

# Backend under test. Previously `run_golden.sh --backend=llvm` was
# accepted and silently IGNORED (run() forwarded fixed arguments), so the
# suite only ever exercised the default backend even when LLVM was
# requested. Select explicitly with BACKEND=llvm (or --backend=llvm); the
# flag is appended to every compiler invocation. Default is unchanged.
BACKEND="${BACKEND:-}"
for _a in "$@"; do
    case "$_a" in --backend=*) BACKEND="${_a#--backend=}";; esac
done
BACKEND_FLAG=""
[ -n "$BACKEND" ] && BACKEND_FLAG="--backend=$BACKEND"
echo "Backend under test: ${BACKEND:-default}"

# `~link "core"` etc. resolve against <repo>/library; make that independent of
# the directory the suite is started from.
export XPHAGE_HOME="${XPHAGE_HOME:-$(cd "$DIR/../.." && pwd)}"

# stdout only / stderr only (the compiler's own progress lines are filtered as
# in run()). Needed where the two streams are asserted separately, e.g. panic.
run_stdout() { "$XPHAGE" "$@" $BACKEND_FLAG 2>/dev/null | grep -av "^\[ok\]" | grep -av "^\[xp " | grep -av "^\[multi\]"; }
run_stderr() { "$XPHAGE" "$@" $BACKEND_FLAG 2>&1 >/dev/null | sed 's/\x1b\[[0-9;]*m//g' | grep '^panic:'; }
# grep -a: program output may contain NUL bytes (io tests); BSD grep
# otherwise reports "Binary file matches" instead of the output.
# The NetBSD linker warns about the compatibility cabs() symbol on
# stderr; that is toolchain noise, not program output.
run() { "$XPHAGE" "$@" $BACKEND_FLAG 2>&1 | grep -av "^\[ok\]" | grep -av "^\[xp " | grep -av "^\[multi\]" | grep -av "reference to compatibility" | grep -av "^ld: .* in function"; }

check_eq() {
    local name="$1" got="$2" exp="$3"
    if [ "$got" = "$exp" ]; then
        echo -e "  ${G}✓${X} $name"; PASS=$((PASS+1))
    else
        echo -e "  ${R}✗${X} $name"
        echo -e "    ${Y}expected:${X}"; echo "$exp" | sed 's/^/      /'
        echo -e "    ${Y}got:${X}";      echo "$got" | sed 's/^/      /'
        FAIL=$((FAIL+1))
    fi
}
# Compare a program's output with the contents of an expected-output file.
# Used by the large generated suites: the .expected files come from an
# independent Python oracle (tests/gen/gen_string_tests.py regenerates both the
# programs and the expectations), not from the compiler being tested.
check_file() { check_eq "$1" "$(run "$2")" "$(cat "$3")"; }

# A check that only makes sense on one backend (the default counts as
# "transpiler"). Elsewhere it is reported as skipped, never as a pass, so a
# known unsupported feature is visible in the output instead of hidden.
check_eq_only() {
    local only="$1"; shift
    if [ -z "$BACKEND" ] && [ "$only" = "transpiler" ] || [ "$BACKEND" = "$only" ]; then
        check_eq "$@"
    else
        echo -e "  ${Y}-${X} $1  (skipped: needs backend '$only')"
    fi
}
# Error code (XPnnnn) of the first diagnostic the compiler prints for a program.
err_code() { run "$@" | sed 's/\x1b\[[0-9;]*m//g' | grep -o 'XP[0-9]\{4\}' | head -1; }
section() { echo -e "\n${C}── $1 ──${X}"; }

section "Implicit main (top-level statements, pulse declarations interleaved)"
check_eq "top-level beam + pulse + beam (one implicit main)" "$(run "$DIR/implicit_main.xp")" "Hello, world!
Hello, XPhage!" "global 'name' with non-constant initializer"

section "Calculator (3 file formats)"
CALC_EXP="calc=42
sq(7)=49
fib(10)=34
max=99"
A=$(run "$DIR/calculator/calc.xp")
B=$(run "$DIR/calculator/calc.xh" "$DIR/calculator/calc.xp0")
C=$(run "$DIR/calculator/calc_split.xp")
check_eq "single .xp"     "$A" "$CALC_EXP"
check_eq ".xh + .xp0"     "$B" "$CALC_EXP"
check_eq "A == B"          "$A" "$B"
check_eq "B == C"          "$B" "$C"

section "Todo Logic (2 formats)"
TODO_EXP="added: Buy milk
added: Write code
done: Buy milk
open=1"
A=$(run "$DIR/todo/todo.xp")
B=$(run "$DIR/todo/todo.xh" "$DIR/todo/todo.xp0")
check_eq "single .xp" "$A" "$TODO_EXP"
check_eq ".xh + .xp0" "$B" "$TODO_EXP"
check_eq "A == B"      "$A" "$B"

section "Event System (2 formats)"
EV_EXP="login: nahid
purchase: book
purchase: pen
total=2"
A=$(run "$DIR/events/events.xp")
B=$(run "$DIR/events/events.xp0")
check_eq "single .xp" "$A" "$EV_EXP"
check_eq ".xp0 only"  "$B" "$EV_EXP"
check_eq "A == B"      "$A" "$B"

section "Config Loader (2 formats)"
CFG_EXP="host=api.xphage.dev
port=443
valid=true"
A=$(run "$DIR/config/config.xp")
B=$(run "$DIR/config/config.xh" "$DIR/config/config.xp0")
check_eq "single .xp" "$A" "$CFG_EXP"
check_eq ".xh + .xp0" "$B" "$CFG_EXP"
check_eq "A == B"      "$A" "$B"

section "Declaration Order Independence (3 orderings)"
ORD_EXP="val=50
label=squared
counter=5
limit=100"
O1=$(run "$DIR/order_independence/order1.xp")
O2=$(run "$DIR/order_independence/order2.xp")
O3=$(run "$DIR/order_independence/order3.xp")
check_eq "order1 (forge→pulse→flux→exec)" "$O1" "$ORD_EXP"
check_eq "order2 (pulse→forge→exec→flux)" "$O2" "$ORD_EXP"
check_eq "order3 (flux→pulse→forge→exec)" "$O3" "$ORD_EXP"
check_eq "by-value type deps declared after their users (forge→forge, forge→enum)" "$(run "$DIR/order_independence/order_types_reversed.xp")" "deep 5 2.5 true
w
high"
check_eq "1==2" "$O1" "$O2"
check_eq "2==3" "$O2" "$O3"

section "Mixed Combinations (2 input combos)"
MX_EXP="localhost:8080
requests=2"
A=$(run "$DIR/mixed_combo/combo_a.xp")
B=$(run "$DIR/mixed_combo/combo_b.xh" "$DIR/mixed_combo/combo_b.xp0")
check_eq "combo_a: all in .xp" "$A" "$MX_EXP"
check_eq "combo_b: .xh + .xp0" "$B" "$MX_EXP"
check_eq "A == B" "$A" "$B"

section "Realm/Namespace (2 formats — types, nested realm, use)"
REALM_EXP="len_sq=25
area=12.5664
champion"
A=$(run "$DIR/realm_test/realm.xp")
B=$(run "$DIR/realm_test/realm.xh" "$DIR/realm_test/realm.xp0")
check_eq "single .xp"  "$A" "$REALM_EXP"
check_eq ".xh + .xp0"  "$B" "$REALM_EXP"
check_eq "A == B"       "$A" "$B"
check_eq "same member name in two realms" \
    "$(run "$DIR/realm_test/same_name.xp")" "7
60
7
60"
check_eq "file-scope realm (package style) + realm main entry" \
    "$(run "$DIR/realm_test/package_style.xp")" \
    "hello from AeonCoreX::Capsid title=Capsid tabs=3 sqrt=9"
check_eq "file-scope realm library + qualified use from app file" \
    "$(run "$DIR/realm_test/package_lib.xp" "$DIR/realm_test/package_app.xp")" \
    "capsid 0.1.0 tab=main.xp"

echo ""
section "Generics (monomorphization)"
# Identifier args + nested generic parameter types must infer T; generic
# templates must never leak an un-substituted Box__T into the output.
check_eq "identifier arg infers T (Box<T>)"   "$(run "$DIR/generics/box_identity_infer.xp")"   "v=42"
check_eq "multiple type params (Pair<A,B>)"   "$(run "$DIR/generics/multi_param.xp")"          "a=7 b=hello"
check_eq "Vec<T> parameter, two instantiations" "$(run "$DIR/generics/vec_param.xp")"          "f=10
g=ann"
check_eq "shared specialization (Box<int> x2)" "$(run "$DIR/generics/shared_specialization.xp")" "x=1 y=2"
check_eq "nested generics Box<Box<int>>"      "$(run "$DIR/generics/nested_box.xp")"           "deep=5"
# Parameter-passing semantics per the book (ch.7.5 / 12.1): plain = copy,
# ref = const&, mut_ref = &. Collection method dispatch must work on params.
check_eq "Vec param by value = copy"          "$(run "$DIR/generics/vec_by_value.xp")"         "n=0"
check_eq "Vec param mut_ref mutates caller"   "$(run "$DIR/generics/vec_by_ref.xp")"           "n=2"
check_eq "generic unwrap instantiates for an enum type (variant-construction fallback)" "$(run "$DIR/generics/enum_unwrap_or.xp")" "red
red2"

section "Enums: Option<T> / Result<T,E> as ordinary generic enums"
# Option and Result are plain user-declared generic enums (no compiler
# special-casing); these guard the generic-enum machinery they rely on.
check_eq "Option<int> Some/None"            "$(run "$DIR/enums/option_basic.xp")"          "some=42
none"
check_eq "Result<int,str> Ok/Err"           "$(run "$DIR/enums/result_basic.xp")"          "ok=5
err=div by zero"
check_eq "Option<int>+Option<str>+Result"   "$(run "$DIR/enums/multi_instantiation.xp")"   "int=7
str=ann
err=bad"
check_eq "Result<Option<int>,str> (nested)" "$(run "$DIR/enums/result_of_option.xp")"      "found=50"
check_eq "Option<Vec<int>>"                 "$(run "$DIR/enums/option_of_vec.xp")"         "len=2"
# Pre-existing sema bug (not generics): a probe arm's payload binding was
# invisible to the analyzer whenever used as a call argument / inner subject.
check_eq "probe binding usable as argument" "$(run "$DIR/enums/probe_binding_as_arg.xp")"  "n=3
circle=3"
check_eq "probe binding as inner subject"   "$(run "$DIR/enums/probe_binding_as_subject.xp")" "circle=4"
# Arm temporaries die on the arm path: a string-literal argument in the
# untaken Some arm of a None must not be destroyed after the probe
# (LLVM backend freed a garbage pointer; the algo2 segfault).
check_eq "probe arm temporaries scoped to the arm" "$(run "$DIR/enums/probe_arm_temp_scope.xp")" "first none
second 1
two
done"

section "Enums (continued): nesting, payload types, arity, arguments"
check_eq "Result<Option<Option<int>>,str> (3 deep)" "$(run "$DIR/enums/three_deep_nesting.xp")" "k=-1 err=neg
k=0 outer-none
k=1 inner-none
k=7 deep=700"
check_eq "int/float/bool/str payloads in one enum"  "$(run "$DIR/enums/mixed_payload_types.xp")" "int 42
float 2.5
bool true
str hi
nothing"
check_eq "multi-field variants Point(x,y)"          "$(run "$DIR/enums/multi_field_variants.xp")" "point 3,4
named age=30
quit"
check_eq "3-field variant, reordered binding names" "$(run "$DIR/enums/three_field_variant.xp")" "cube box n=5 w=2.5
pair p n=9
dot"
check_eq "Option<int/str/float>+Result<str,int>, one binding name" "$(run "$DIR/enums/four_instantiations.xp")" "str=ann
int=7
float=2.5
err=404"
check_eq "enum passed as a function argument"       "$(run "$DIR/enums/enum_as_argument.xp")" "green"
check_eq "forge payload in Result (IoError), probe + ?" "$(run "$DIR/enums/forge_payload_result.xp")" "a-ok payload-data
a-err kind=7 msg=disk gone
b-ok wrapped:payload-data
b-err kind=7 msg=disk gone
c-some 50
c-none
d-err kind=7 msg=disk gone"
check_eq "forge payloads: Option<Rich>, Result<Rich,Rich>, multi-field variant" "$(run "$DIR/enums/forge_payload_shapes.xp")" "opt deep 5 2.5 true
opt none
ok deep 5 2.5 true
err errside 9 0.5 false
wgood deep 5 2.5 true
wbad 41 deep 5
wempty"
check_eq "nested forge field built by a nested spawn, returned from a pulse" "$(run "$DIR/enums/nested_forge_spawn.xp")" "deep 5 2.5 true"
check_eq "enum-typed forge field, probed" "$(run "$DIR/enums/enum_field_forge.xp")" "deep
high"
check_eq "comma-separated forge fields: prompt parse error, no parser spin" "$(run "$DIR/enums/neg_forge_comma_fields.xp" | sed 's/\x1b\[[0-9;]*m//g' | grep -o 'Unexpected token in forge field list' | head -1)" "Unexpected token in forge field list"

section "Collections and value semantics (backend parity)"
check_eq "Vec push/len/get"                         "$(run "$DIR/generics/vec_ops_toplevel.xp")" "len=3
first=10
last=30"
check_eq "Vec first/last methods"                   "$(run "$DIR/generics/vec_first_last.xp")"     "7
9
alpha
omega"
check_eq "Vec by-value param is a real copy"        "$(run "$DIR/generics/vec_copy_semantics.xp")" "inside=3
outside=1"
check_eq "generic call type inferred from a computed argument" "$(run "$DIR/generics/computed_arg_inference.xp")" "some -10
some 21
some 15
somef 0.75"
check_eq "generic pulse returning str (unannotated)" "$(run "$DIR/generics/generic_fn_returns_str.xp")" "s=hello
n=41"
check_eq "bool interpolation"                       "$(run "$DIR/generics/bool_interpolation.xp")" "b=true"

section "? error propagation (Result / Option are ordinary generic enums)"
check_eq "Result: ok and both early-return points"      "$(run "$DIR/propagate/basic_result.xp")"        "ok=3
err=bad input
err=bad input"
check_eq "Option: Some/None through a chain"            "$(run "$DIR/propagate/option_chain.xp")"        "d1=some 20
d9=none
s12=some 30
s19=none
s91=none"
check_eq "probe on a call result directly (Option, Result, nested)" "$(run "$DIR/propagate/probe_call_result.xp")" "some 9
none
ok 7
err cannot parse q
nested 16"
check_eq "operands evaluate left to right, stop at first failure" "$(run "$DIR/propagate/evaluation_order.xp")" "eval A
eval B
eval C
=> ok 111
eval A
eval B
=> err B failed
eval A
=> err A failed"
check_eq "short-circuit: flag && f()? skips f() when flag false" "$(run "$DIR/propagate/short_circuit.xp")" "=> ok false
parse 5
=> ok true
parse x
=> err bad x"
check_eq "? inside a loop leaves the loop and the pulse"  "$(run "$DIR/propagate/loop_early_exit.xp")"    "i=0 total=0
i=1 total=1
i=2 total=3
=> ok 3
=> err 1 is odd"
check_eq "three-level propagation with str payloads"     "$(run "$DIR/propagate/three_level_chain.xp")"  "ok <[alpha+beta]>
err no such file: zzz
err no such file: nope"
check_eq "? on a variable, not just a call"              "$(run "$DIR/propagate/variable_operand.xp")"   "ok 8
err cannot parse q"
check_eq "enum as the error type"                        "$(run "$DIR/propagate/enum_error_type.xp")"    "k=1 ok 200
k=2 err denied
k=3 err not-found"
check_eq "Vec payload: shadow xs = load(n)?; xs.push"     "$(run "$DIR/propagate/vec_payload.xp")"        "len 4
err negative"
check_eq "? inside a generic pulse"                      "$(run "$DIR/propagate/generic_pulse.xp")"      "ok 42
err nope"
check_eq "? inside an impl method" "$(run "$DIR/propagate/impl_method.xp")" "left 29
err insufficient funds"

section "? diagnostics (rejected by the analyzer, identical on every backend)"
check_eq "XP2040 ? outside any pulse"                    "$(err_code "$DIR/propagate/neg_toplevel.xp")"            "XP2040"
check_eq "XP2041 pulse returns int"                      "$(err_code "$DIR/propagate/neg_returns_int.xp")"         "XP2041"
check_eq "XP2041 pulse returns nothing"                  "$(err_code "$DIR/propagate/neg_returns_void.xp")"        "XP2041"
check_eq "XP2042 operand is not a Result/Option"         "$(err_code "$DIR/propagate/neg_operand_int.xp")"         "XP2042"
check_eq "XP2043 Option used in a Result pulse"          "$(err_code "$DIR/propagate/neg_option_in_result.xp")"    "XP2043"
check_eq "XP2044 error types differ"                     "$(err_code "$DIR/propagate/neg_error_type_mismatch.xp")" "XP2044"
check_eq "XP2045 ? inside an f-string interpolation"     "$(err_code "$DIR/propagate/neg_in_fstring.xp")"          "XP2045"

section "Backend parity (bugs found while building ?)"
check_eq "string == compares content, not addresses"     "$(run "$DIR/parity/string_equality.xp")"       "eq1=1 eq2=0"
check_eq "&& / || do not evaluate the right side needlessly" "$(run "$DIR/parity/short_circuit_ops.xp")" "a=false b=true"
check_eq "unannotated bool atoms print true/false"       "$(run "$DIR/parity/bool_atoms.xp")"            "lit=true cmp=true lg=false neg=false call=true ann=true"
check_eq "probe on a generic-enum parameter; ctor as argument" "$(run "$DIR/parity/param_probe_and_arg_context.xp")" "ok=5"
check_eq "impl method call" "$(run "$DIR/parity/method_call.xp")" "left 30"

section "stdlib: core (Option / Result written in XPhage itself) and the panic primitive"
check_eq "core: option_*/result_* helpers"            "$(run "$DIR/stdlib/core_basic.xp")"      "some1=true none9=true
or1=10 or9=-1
unwrap2=20
ok=true err=true
uo=7 uo2=99"
check_eq "core + ? + conversions (ok_or, to_option)"  "$(run "$DIR/stdlib/core_interplay.xp")"  "d1=14 d2=-1
c=97 d=0
err_some=true ok_some=true"
check_eq "option_unwrap(None): stdout stops at the panic" "$(run_stdout "$DIR/stdlib/core_unwrap_none.xp")" "start"
check_eq "option_unwrap(None): panic message on stderr"   "$(run_stderr "$DIR/stdlib/core_unwrap_none.xp")" "panic: option_unwrap called on None"
check_eq "result_expect(Err, msg): panic uses your message" "$(run_stderr "$DIR/stdlib/core_expect_err.xp")" "panic: could not load config"
check_eq "panic(msg): nothing after it runs"          "$(run_stdout "$DIR/stdlib/panic_primitive.xp")" "before"
check_eq "core: option_some/option_expect/result_unwrap + typed-atom context" "$(run "$DIR/stdlib/core_remaining.xp")" "a=41 u=8 b=41"
check_file "core: cmp/Ordering + min/max/clamp, NaN rules (61 checks)"   "$DIR/stdlib/core_cmp.xp"              "$DIR/stdlib/core_cmp.expected"
check_file "core: Default/Clone/fmt (Display/Debug) (28 checks)"        "$DIR/stdlib/core_default_clone_fmt.xp" "$DIR/stdlib/core_default_clone_fmt.expected"
check_file "core: abs/pow + checked_* arithmetic at the boundaries (619 checks)" "$DIR/stdlib/core_numeric.xp" "$DIR/stdlib/core_numeric.expected"
check_eq "declarations inside a loop body reuse one stack slot (1M iterations)" "$(run "$DIR/stdlib/loop_decl_stack.xp")" "1
499999500000"
check_eq "XPhage-source Vec algorithms (index loop, str ==)" "$(run "$DIR/stdlib/vec_algorithm_in_xphage.xp")" "total=12
count=2"
check_eq "~link in non-entry module (helper links math, entry does not)" "$(run "$DIR/stdlib/multi_link/helper.xp" "$DIR/stdlib/multi_link/main.xp")" "5"
check_eq "~link in non-entry module, entry listed first" "$(run "$DIR/stdlib/multi_link/main.xp" "$DIR/stdlib/multi_link/helper.xp")" "5"
check_eq "~link in .xh logic layer, .xp0 entry does not link" "$(run "$DIR/stdlib/multi_link/lib.xh" "$DIR/stdlib/multi_link/app.xp0")" "NAHID"
check_eq "XP2071 stdlib typo in non-entry module" "$(err_code "$DIR/stdlib/multi_link/typo.xp" "$DIR/stdlib/multi_link/main.xp")" "XP2071"

section "nexus: contracts, implicit self, default methods, Self, multiple bounds"
# Language book Chapter 8. A nexus is a compile-time contract: it is checked by
# the analyzer and every call is statically dispatched on the concrete type.
check_eq "book 8.2: impl-for, implicit self, bounded dispatch" "$(run "$DIR/nexus/book_animal.xp")" "Woof
Rex says Woof on 4 legs
Tom says Meow on 4 legs"
check_eq "book 8.4: default methods (inherited, overridden, via a bound)" "$(run "$DIR/nexus/default_methods.xp")" "> direct
> [INFO] default
> [WARN] w
q:[INFO] i
overridden:w2
> [INFO] via generic"
check_eq "Self in nexus signatures and impl bodies (spawn Self)" "$(run "$DIR/nexus/self_type.xp")" "true
false
2"
check_eq "multiple bounds: T: Named + Aged" "$(run "$DIR/nexus/multi_bound.xp")" "Ada (36)"
check_eq "nexus declared in a realm, default method through it" "$(run "$DIR/nexus/realm_nexus.xp")" "roar!"
check_eq "generic impl<T>: bare-form methods, -> Self, spawn Self" "$(run "$DIR/nexus/generic_impl_self.xp")" "5
9"
check_eq "tri-modular: nexus + impl in .xh, caller in .xp0" "$(run "$DIR/nexus/shapes.xh" "$DIR/nexus/shapes.xp0")" "rect: 12"

section "associated functions: Type::f(), T::f(), explicit type arguments"
# A `pulse` member without `self` has no receiver: an associated function. After
# monomorphization they are hoisted to free functions, so no backend special-cases them.
check_eq "inherent associated fns, Self::new() inside an impl" "$(run "$DIR/nexus/assoc_inherent.xp")" "7
0
2"
check_eq "nexus associated fns: T::default(), static default via Self::, make<T>()" "$(run "$DIR/nexus/assoc_default_trait.xp")" "100
3
true
false"
check_eq "associated fn of a realm member, called from inside and outside" "$(run "$DIR/nexus/assoc_realm.xp")" "1
11"
check_eq "explicit type arguments f<A, B>(...); a < b still compares" "$(run "$DIR/nexus/explicit_type_args.xp")" "7
s
0
true"

section "nexus implemented for primitives (impl Ord for int, impl Default for str, ...)"
# A method of a primitive receiver becomes a free function `int__cmp(self, other)`;
# a call on a receiver whose type is known (a bounded `a: T` after monomorphization,
# a typed local, a field) is rewritten to it.
check_eq "Ord + Default for int and str through generic bounds, default method lt()" "$(run "$DIR/nexus/prim_impls.xp")" "9
pear
true
false
0
[]"
check_eq "string concat, ordering and equality; float arithmetic slot" "$(run "$DIR/nexus/prim_strings.xp")" "pear-x
false
true
true
false
true
true
3"

section "sized numeric types (i8..u64, isize/usize, f32; aliases int=i64 float=f64 byte=u8)"
# Language extension, rules in compiler/xphage_sema/include/numeric_types.hpp. Every
# expected value below was worked out by hand; all three backends must agree.
check_eq "wrap-around arithmetic, shifts, saturating/extending casts, f32, printing of every width" "$(run "$DIR/numeric/wrap_arith.xp")" "44
206
32
-128
-2147483648
4294967295
18446744073709551615
0
65534
28
14
15
-128
44
4294967295
3
-3
2147483647
0
-56
18446744073709551615
0.1
0.3
200 127 0.1 44
true
true"
check_eq "sized struct fields/params/returns, typed range loops, u64 hash, compound and bitwise ops" "$(run "$DIR/numeric/structs_loops_bits.xp")" "4 20 9
1395
4932904490461320209
-25536
-6384
1
191
78
78"
check_eq "bitwise/shift precedence: a & 1 == 0 is (a & 1) == 0, & > ^ > |, shift looser than +" "$(run "$DIR/numeric/bitwise_precedence.xp")" "even
b-odd
true
true
4
4
10
7
4
3
2
true
4
254"
check_eq "Vec<u8> and Vec<f32> element types" "$(run "$DIR/numeric/collections_f32.xp")" "432
255
3.75"
check_eq "impl Ord for u8/i32 through a generic bound; i64/f64/byte aliases" "$(run "$DIR/numeric/generic_impls.xp")" "200
-5
7
10
3"
check_eq "extern "C" with exact-width i32 / usize signatures" "$(run "$DIR/numeric/ffi_widths.xp")" "65
true
5"
check_eq "extern \"C\" raw pointers (*mut/*const, casts, compare; libc malloc/memcpy)" "$(run "$DIR/numeric/ffi_pointers.xp")" "true
true
0
false
true
true
true
2718
0"
check_eq "extern \"C\" libc name collisions (labs/getenv/abs/strlen/malloc) agree on all backends" "$(run "$DIR/numeric/ffi_libc_collision.xp")" "5
7
5
true
true
ok"
check_eq "extern \"C\" struct-by-value (libc div/ldiv returns, complex param)" "$(run "$DIR/numeric/ffi_struct.xp")" "3
2
14
2
5"
check_eq "XP2077 forge with str field in extern signature is a hard error" "$(err_code "$DIR/numeric/err_ffi_struct_str.xp")" "XP2077"
check_eq "XP2064 raw-pointer arithmetic is a hard error" "$(err_code "$DIR/numeric/err_ptr_arith.xp")" "XP2064"
check_eq "XP2064 raw-pointer cast to float is a hard error" "$(err_code "$DIR/numeric/err_ptr_cast.xp")" "XP2064"
check_eq "generic T: Numeric arithmetic wraps per concrete type after monomorphization" "$(run "$DIR/numeric/generic_numeric.xp")" "44
3.75
7
3.5
-2
3705032704"
check_eq "literal forms: separators, hex, binary, suffixes, exponent" "$(run "$DIR/numeric/literals.xp")" "1255
170
-128
1000
5
4294967295"
check_eq "%= &= |= ^= <<= >>= on int and on sized types" "$(run "$DIR/numeric/compound_ops.xp")" "16
4"

# Extended numeric types (decimal / bigint / SIMD lanes) are
# implemented by the transpiler backend; the IR backends reject
# them by name at the interface guard until they grow a
# representation, so these checks are transpiler-only and report
# as skipped elsewhere. Expected values cross-checked against
# Python's decimal/int oracles.
check_eq_only "transpiler" "decimal: exact base-10, scale, 34-digit half-even division, quantize" "$(run "$DIR/numeric/extended_decimal.xp")" "59.97
0.3
0.3333333333333333333333333333333333
0.6666666666666666666666666666666667
2.50
1.00
1.02
true
2
3.50
19.99
5.0"
check_eq_only "transpiler" "bigint: arbitrary precision, truncating div/mod, bitwise, shifts, pow, gcd" "$(run "$DIR/numeric/extended_bigint.xp")" "123456789012345678901234567891
15241578753238836750495351562536198787501905199875019052100
1267650600228229401496703205376
-3
-1
6
15
4080
-1
-3
123456789012345678901234567890123456789"
check_eq_only "transpiler" "SIMD lanes f32x4/f64x2/i32x4/i64x2: lane arithmetic, dot, sum, splat, lane write" "$(run "$DIR/numeric/extended_simd.xp")" "[11, 22, 33, 44]
300
10
2
[9, 2, 3, 4]
[1, 4, 9, 16]
10
8
8.5
30000000000"

section "numeric type diagnostics"
check_eq "XP2051 literal does not fit its type" "$(err_code "$DIR/numeric/neg_literal_range.xp")" "XP2051"
check_eq "XP2050 operands of different sized types" "$(err_code "$DIR/numeric/neg_mixed_types.xp")" "XP2050"
check_eq "XP2052 unary minus on an unsigned type" "$(err_code "$DIR/numeric/neg_unsigned_negate.xp")" "XP2052"
check_eq "XP2050 argument type (int into u8)" "$(err_code "$DIR/numeric/neg_arg_type.xp")" "XP2050"
check_eq "XP2050 float literal where an integer type is declared" "$(err_code "$DIR/numeric/neg_float_to_int.xp")" "XP2050"
check_eq "XP2050 no implicit widening u8 -> u16" "$(err_code "$DIR/numeric/neg_widen_implicit.xp")" "XP2050"
check_eq "XP2050 struct field initializer type" "$(err_code "$DIR/numeric/neg_field_type.xp")" "XP2050"
check_eq "XP2054 integer suffix on a float literal" "$(err_code "$DIR/numeric/neg_float_suffix.xp")" "XP2054"
check_eq "XP2053 shift of a float" "$(err_code "$DIR/numeric/neg_shift_float.xp")" "XP2053"
check_eq "XP2050 decimal mixed with int variable" "$(err_code "$DIR/numeric/neg_extended_mixed.xp")" "XP2050"
check_eq "XP2057 unknown decimal method" "$(err_code "$DIR/numeric/neg_extended_method.xp")" "XP2057"

section "char (Unicode scalar value) and the str byte/char primitives"
# `str` is UTF-8 text with five primitives (len, byte_at, char_at, char_len_at, slice);
# richer string operations are library code on top of them. Values checked by hand:
# "héllo, 世界!" is 15 bytes and 10 characters.
check_eq "char literals/escapes, casts (invalid scalar -> U+FFFD), UTF-8 str primitives, Vec<char>" "$(run "$DIR/char/chars_and_str.xp")" "a
é
世
true
true
97
19990
λ
�
�
15
10
104
é
2
世
hé
[aé世] 97
ß
tab	hereéA"
check_eq "XP2055 arithmetic on char"            "$(err_code "$DIR/char/neg_char_arith.xp")"          "XP2055"
check_eq "XP2050 char compared with an int"     "$(err_code "$DIR/char/neg_char_vs_int.xp")"         "XP2050"
check_eq "XP2056 float cast to char"            "$(err_code "$DIR/char/neg_cast_float_to_char.xp")"  "XP2056"
check_eq "XP2057 str has no such method"        "$(err_code "$DIR/char/neg_str_unknown_method.xp")"  "XP2057"
check_eq "XP2058 str method arity"              "$(err_code "$DIR/char/neg_str_arity.xp")"           "XP2058"
check_eq "XP2055 negating a char"               "$(err_code "$DIR/char/neg_char_negate.xp")"         "XP2055"

section "nexus diagnostics (rejected by the analyzer, identical on every backend)"
check_eq "XP2015 impl is missing a required method"        "$(err_code "$DIR/nexus/neg_missing_method.xp")"          "XP2015"
check_eq "XP2016 impl of an unknown nexus"                 "$(err_code "$DIR/nexus/neg_unknown_nexus_impl.xp")"      "XP2016"
check_eq "XP2016 bound names an unknown nexus"             "$(err_code "$DIR/nexus/neg_unknown_bound.xp")"           "XP2016"
check_eq "XP2017 method arity differs from the nexus"      "$(err_code "$DIR/nexus/neg_arity.xp")"                   "XP2017"
check_eq "XP2017 method return type differs"               "$(err_code "$DIR/nexus/neg_return_type.xp")"             "XP2017"
check_eq "XP2018 method is not a member of the nexus"      "$(err_code "$DIR/nexus/neg_extra_method.xp")"            "XP2018"
check_eq "XP2014 a nexus used as a parameter type"         "$(err_code "$DIR/nexus/neg_nexus_as_type.xp")"           "XP2014"
check_eq "XP2012 second bound of T: A + B not satisfied"   "$(err_code "$DIR/nexus/neg_bound_unsatisfied_multi.xp")" "XP2012"
check_eq "XP2012 a primitive without the impl does not satisfy the bound"  "$(err_code "$DIR/nexus/neg_prim_missing.xp")" "XP2012"
check_eq "XP2019 associated function does not exist on the type"  "$(err_code "$DIR/nexus/neg_assoc_unknown.xp")"   "XP2019"
check_eq "XP2019 T::f() but no bound declares f"                  "$(err_code "$DIR/nexus/neg_assoc_unbounded.xp")" "XP2019"
check_eq "XP2017 nexus says associated fn, impl wrote a method"   "$(err_code "$DIR/nexus/neg_assoc_vs_method.xp")" "XP2017"
check_eq "XP2022 duplicate impl of a nexus for a type"             "$(err_code "$DIR/nexus/neg_duplicate_impl.xp")"         "XP2022"
check_eq "XP2022 generic impl overlaps a concrete impl"            "$(err_code "$DIR/nexus/neg_overlap_generic_concrete.xp")" "XP2022"
check_eq "XP2022 alpha-renamed generic impls overlap"              "$(err_code "$DIR/nexus/neg_overlap_alpha.xp")"            "XP2022"
check_eq "non-overlapping generic and concrete impls coexist"      "$(run "$DIR/nexus/overlap_ok.xp")"                        "box
circle"
check_eq "XP2023 orphan impl of a stdlib nexus for a primitive"     "$(err_code "$DIR/nexus/neg_orphan_impl.xp")"            "XP2023"
check_eq "orphan rule legal shapes: stdlib nexus/local type, local nexus/primitive" "$(run "$DIR/nexus/orphan_ok.xp")" "36C
7!"
check_eq "XP2023 orphan impl across dependency-package boundary" "$(err_code "$DIR/nexus/orphan_dep/dep/dep.xp" "$DIR/nexus/orphan_dep/app/main.xp")" "XP2023"
check_eq "dependency nexus for local type is legal" "$(run "$DIR/nexus/orphan_dep/dep/dep.xp" "$DIR/nexus/orphan_dep_ok/app/main.xp")" "gadget"
check_eq "same package version in a second checkout is one owner" "$(run "$DIR/nexus/orphan_same_version/dep_a/dep.xp" "$DIR/nexus/orphan_same_version/dep_b/main.xp")" "same-version"
check_eq "XP2023 versioned duplicate is a second owner" "$(err_code "$DIR/nexus/orphan_versioned/dep_v1/dep.xp" "$DIR/nexus/orphan_versioned/dep_v2/main.xp")" "XP2023"
check_eq "XP2023 Vec<Local> is not fundamental-type local"         "$(err_code "$DIR/nexus/neg_orphan_vec_local.xp")"            "XP2023"
check_eq "XP2023 Option<Local> is not fundamental-type local"      "$(err_code "$DIR/nexus/neg_orphan_option_local.xp")"         "XP2023"
check_eq "XP2023 re-export via use does not transfer ownership" "$(err_code "$DIR/nexus/orphan_reexport/dep/dep.xp" "$DIR/nexus/orphan_reexport/app/main.xp")" "XP2023"

section "control flow and integer width (bugs found while writing the string module)"
check_eq "if/elif/else chains pick the right branch (all backends)" "$(run "$DIR/control/elif_else_chains.xp")" "a=101112 b=101112 c=101112 d=10111213"
check_eq "a declaration inside an else block is visible there"       "$(run "$DIR/control/else_block_scope.xp")"  "4
3
0
99"
check_eq "int is 64-bit (no 32-bit wrap in unannotated bindings)"     "$(run "$DIR/numeric/int_is_64bit.xp")"      "10000000000
9000000000
9223372036854775807"
check_eq "break / continue in for, while and nested loops"           "$(run "$DIR/loops/break_continue.xp")"      "18
16
6"
check_eq "ref Vec<T> parameter; Vec returned by a call"               "$(run "$DIR/stdlib/vec_ref_param_and_call_result.xp")" "2
9"
check_eq "ref/mut_ref forge params alias the caller (splitmix64, early return)" "$(run "$DIR/stdlib/forge_ref_params.xp")" "13679457532755275413
2949826092126892291
5139283748462763858
15755400384260043881
13064056694810536146
84
42
105
105
1205
1205"
check_eq "probe on stdlib call results directly (option_some, stat_variance)" "$(run "$DIR/stdlib/probe_call_result_stdlib.xp")" "some 42
var 1.25
none"
check_eq "bare return: void/value/main defaults, statement after it unreachable" "$(run "$DIR/control/bare_return.xp")" "early
0

0
done"
check_eq "pulse main() -> int returns a value with no backend diagnostic noise" "$(run "$DIR/control/main_return_int.xp")" "main-int"
check_eq "user variables named argv/argc inside pulse main (entry-point params must not collide)" "$(run "$DIR/control/argv_shadow_main.xp")" "argv=15 argc=user-argc
entry-names=7
os_argc=1"
check_eq "user variables named argv/argc at top level (implicit main)" "$(run "$DIR/control/argv_shadow_implicit.xp")" "argv=top-argv! argc=7"
check_eq "module globals named argv/argc read and written inside pulse main" "$(run "$DIR/control/argv_shadow_global.xp")" "global argv=21 argc=22 sum=43"
check_eq "probe arm written Pattern => body is a hard error suggesting diverge/->" "$(run "$DIR/control/probe_fat_arrow.xp" | sed 's/\x1b\[[0-9;]*m//g' | grep -o "probe arms are written" | head -1)" "probe arms are written"
check_eq "vortex/finally runs on fallthrough, return, break, continue and ? (all backends)" "$(run "$DIR/control/vortex_finally.xp")" "finally x=99
early(1)=2
try-fallthrough
finally x=99
early(0)=99
body 1
cleanup 1
cleanup 2
body 3
cleanup 3
cleanup 4
try x=2
finally x=1
inner try
inner finally
outer try
outer finally
finally log=ok 6
finally log=start
done"
check_eq "XP2079 return escaping a finally block" "$(err_code "$DIR/control/vortex_finally_escape.xp")" "XP2079"

section "stdlib: string (written in XPhage; expected output computed by a Python oracle)"
check_file "string: size, shape, search  (57 checks)"                "$DIR/stdlib/string_search.xp"    "$DIR/stdlib/string_search.expected"
check_file "string: slice/case/trim/split/join/replace/pad (215)"    "$DIR/stdlib/string_transform.xp" "$DIR/stdlib/string_transform.expected"
check_file "string: parse/format/hex/utf-8 (144 checks)"             "$DIR/stdlib/string_convert.xp"   "$DIR/stdlib/string_convert.expected"
check_file "string: str_compare/str_hash ordering+hashing, collections sort/search on Vec<str> (37 checks)" "$DIR/stdlib/string_order_hash.xp" "$DIR/stdlib/string_order_hash.expected"
check_eq "flux (module-level mutable state) under an explicit main; u64 xorshift" "$(run "$DIR/stdlib/flux_state_explicit_main.xp")" "3
3
8748534153485358512
3040900993826735515"
check_eq "str_to_int(bad) panics, stdout stops"        "$(run_stdout "$DIR/stdlib/string_panic_to_int.xp")"  "before"
check_eq "str_to_int(bad) panic message"               "$(run_stderr "$DIR/stdlib/string_panic_to_int.xp")"  "panic: str_to_int: not a valid integer"
check_eq "str_char_at out of range panics"             "$(run_stderr "$DIR/stdlib/string_panic_char_at.xp")" "panic: str_char_at: index out of range"

section "stdlib: math (written in XPhage, libm via extern \"C\"; expected output computed by a Python oracle)"
check_file "math: libm + float helpers + interpolation (92 checks)"  "$DIR/stdlib/math_libm.xp"  "$DIR/stdlib/math_libm.expected"
check_eq "math: abs keeps its XPhage-level name and values" "$(run "$DIR/stdlib/math_abs_name.xp")" "2.5
3.25
0"
# The generated C++ symbol must be xp_abs, never a global
# `double abs(double)` (macOS libc++ std::abs noexcept collision).
# Both C++ emitters: transpiler via --emit=cpp, XIL via a build.
ABS_CPP=$( cd "$XPHAGE_HOME" && "$XPHAGE" --emit=cpp "$DIR/stdlib/math_abs_name.xp" >/dev/null 2>&1; echo "$(grep -c 'double xp_abs(double' a.out_gen.cpp) $(grep -c 'double abs(double' a.out_gen.cpp)" )
check_eq "math: transpiler emits xp_abs, no global double abs(double)" "$ABS_CPP" "2 0"
ABS_XIL=$( cd "$XPHAGE_HOME" && "$XPHAGE" --backend=xil build "$DIR/stdlib/math_abs_name.xp" >/dev/null 2>&1; echo "$(grep -c 'double xp_abs(double' a.out_xil_gen.cpp) $(grep -c 'double abs(double' a.out_xil_gen.cpp)" )
check_eq "math: XIL emits xp_abs, no global double abs(double)" "$ABS_XIL" "2 0"
check_file "math: integer helpers + bit operations (59 checks)"     "$DIR/stdlib/math_int.xp"   "$DIR/stdlib/math_int.expected"
check_file "math: Vec<float> statistics, Option on empty (40)"       "$DIR/stdlib/math_stats.xp" "$DIR/stdlib/math_stats.expected"
check_file "math: explicit-state splitmix64 Rng (37 checks)"         "$DIR/stdlib/math_rng.xp"   "$DIR/stdlib/math_rng.expected"
check_file "math: Vec2/Vec3 operations (77 checks)"                  "$DIR/stdlib/math_vec.xp"   "$DIR/stdlib/math_vec.expected"
check_file "io: files/dirs/paths + Result error kinds"               "$DIR/stdlib/io_files.xp"   "$DIR/stdlib/io_files.expected"
check_file "io: recursive walk + atomic write + remove_all (deterministic order, failure leaves original)" "$DIR/stdlib/io_walk_atomic.xp" "$DIR/stdlib/io_walk_atomic.expected"
check_file "io: path components/join_all/strip_prefix/relative_to/with_file_name (50 checks, Python oracle)" "$DIR/stdlib/io_path_components.xp" "$DIR/stdlib/io_path_components.expected"
check_file "net: TCP loopback pair, EOF/timeout/refused/DNS errors"  "$DIR/stdlib/net_tcp.xp"    "$DIR/stdlib/net_tcp.expected"
check_file "net: nonblocking readiness wait (async IO)"              "$DIR/stdlib/net_async.xp"  "$DIR/stdlib/net_async.expected"
check_file "net: UDP loopback datagrams + timeout + bad host"        "$DIR/stdlib/net_udp.xp"    "$DIR/stdlib/net_udp.expected"
check_file "net: HTTP/1.0 client — parser + socket-pair round trip"  "$DIR/stdlib/net_http.xp"   "$DIR/stdlib/net_http.expected"
check_file "net: HTTP server + full client (POST/headers/query/404/400/chunked)" "$DIR/stdlib/net_http_server.xp" "$DIR/stdlib/net_http_server.expected"
check_file "net: TLS/HTTPS via OpenSSL (verified CA, sysCA reject, XPhage HTTPS server)" "$DIR/stdlib/net_tls.xp" "$DIR/stdlib/net_tls.expected"
check_file "net: binary-safe TCP/UDP, URL parse, redirects, concurrent server" "$DIR/stdlib/net_binary.xp" "$DIR/stdlib/net_binary.expected"
check_file "os: platform/env/process invariants"                     "$DIR/stdlib/os_basics.xp"  "$DIR/stdlib/os_basics.expected"
check_file "process: argv spawn/run/communicate/wait/try_wait/kill/timeout, stdin+stdout+stderr exact (POSIX)" "$DIR/stdlib/process_basic.xp" "$DIR/stdlib/process_basic.expected"
check_file "clock: monotonic non-decreasing, precise at-least sleep, deadlines, exact Instant arithmetic" "$DIR/stdlib/clock_basic.xp" "$DIR/stdlib/clock_basic.expected"
check_file "filelock: advisory shared/exclusive, try contention is Ok(None), timeout, probe" "$DIR/stdlib/filelock_basic.xp" "$DIR/stdlib/filelock_basic.expected"
check_file "signal: watch/raise/wait/take counters, ignore/default, shutdown pair, names" "$DIR/stdlib/signal_basic.xp" "$DIR/stdlib/signal_basic.expected"
check_file "mmap: create/open_read/open_read_write, pattern checksum (Python oracle), slice windows, bounds/read-only errors, close syncs" "$DIR/stdlib/mmap_basic.xp" "$DIR/stdlib/mmap_basic.expected"
check_file "os: UTC date arithmetic (Python oracle, 29 checks)"      "$DIR/stdlib/os_dates.xp"   "$DIR/stdlib/os_dates.expected"
# env removal / tty / PATH lookup / metadata (mtime, symlink,
# executable, canonical) / unique temp dirs. stdin from /dev/null
# so the tty checks are exactly false on every run.
check_eq "os/io: env_remove, tty, os_which, mtime/symlink/executable/canonical, make_temp_dir" "$(run "$DIR/stdlib/os_env_meta.xp" </dev/null)" "$(cat "$DIR/stdlib/os_env_meta.expected")"
# env list-all snapshot / permissions / read_link / mtime set /
# symlink creation: exact values + error kinds (POSIX forms).
check_file "os/io: env_all snapshot, permissions, read_link, set_mtime, create_symlink" "$DIR/stdlib/io_os_meta2.xp" "$DIR/stdlib/io_os_meta2.expected"
# argv: the harness's run() compiles and executes with no extra
# arguments, so argc is 1 and arg0 is the produced binary as the
# driver invokes it ("./a.out"). The second check builds the same
# program and runs the binary directly with fixed arguments
# (including one with a space and an empty one) — the driver itself
# has no -- separator to forward arguments through run().
OS_ARGS_NOARGS="argc 1
arg0 some [./a.out]
arg1 none
arg2 none
arg3 none
arg5 none
args len 1"
check_eq "os: argv with no extra arguments (argc/arg0/None)" "$(run "$DIR/stdlib/os_args.xp")" "$OS_ARGS_NOARGS"
OS_ARGS_FIXED="argc 4
arg0 some [./a.out]
arg1 some [alpha]
arg2 some [two words]
arg3 some []
arg5 none
args len 4"
( cd "$XPHAGE_HOME" && "$XPHAGE" build "$DIR/stdlib/os_args.xp" $BACKEND_FLAG >/dev/null 2>&1 )
OS_ARGS_GOT=$( cd "$XPHAGE_HOME" && ./a.out alpha "two words" "" 2>/dev/null )
check_eq "os: argv values from harness-supplied arguments" "$OS_ARGS_GOT" "$OS_ARGS_FIXED"
section "stdlib: collections (typed generic helpers in XPhage over builtin Vec/Map/Set; Python oracle)"
check_file "stage1 perf: string append aliasing, insertion-ordered Map/Set, composite str keys, Vec growth" "$DIR/stdlib/stage1_perf.xp" "$DIR/stdlib/stage1_perf.expected"
check_file "collections: method surface — Map/Set/Vec ops, overwrite, remove counts, clear/is_empty (15 checks)" "$DIR/stdlib/collections_map_set.xp" "$DIR/stdlib/collections_map_set.expected"
check_file "collections: freq/group/set-algebra/dedup scenario via the module (35 checks)" "$DIR/stdlib/collections_typed.xp" "$DIR/stdlib/collections_typed.expected"
check_file "stdlib expansion: higher-order core/collections, string/io/os/json/math additions (Python oracle)" "$DIR/stdlib/stdlib_expansion.xp" "$DIR/stdlib/stdlib_expansion.expected"
check_file "stdlib maturation: StringBuilder, map entry/iteration, os_capture exit code + exact stdout" "$DIR/stdlib/stdlib_mature.xp" "$DIR/stdlib/stdlib_mature.expected"
check_file "bytes bootstrap: endian/varint/zigzag/framing/CRC32/FNV + BitSet/Interner/Arena + agent ~link (Python oracle)" "$DIR/stdlib/bytes_bootstrap.xp" "$DIR/stdlib/bytes_bootstrap.expected"
check_file "toml+semver bootstrap: TOML 1.0 parse/stringify/redefinition errors + SemVer precedence/constraints (tomllib + spec oracle)" "$DIR/stdlib/toml_semver.xp" "$DIR/stdlib/toml_semver.expected"
check_file "string ident scanning: str_take_ident/str_ident_end for xpcompiler ~link loader" "$DIR/stdlib/string_ident.xp" "$DIR/stdlib/string_ident.expected"
check_file "diagnostics: source map + stage-0/xpcompiler diagnostic rendering, caret positions (Python oracle)" "$DIR/stdlib/diagnostics.xp" "$DIR/stdlib/diagnostics.expected"
check_file "glob: fnmatch/path matching, **, braces, classes, sorted filesystem expansion (Python oracle, fnmatch/glob cross-checked)" "$DIR/stdlib/glob.xp" "$DIR/stdlib/glob.expected"
check_file "proptest: seeded generation, edge cases first, greedy shrinking, seed replay (Python oracle)" "$DIR/stdlib/proptest.xp" "$DIR/stdlib/proptest.expected"
# stdin whole-read: pipe three lines (last unterminated) into the program.
STDIN_GOT=$(printf 'alpha\nbeta\ngamma' | run "$DIR/stdlib/stdlib_stdin.xp")
check_eq "io: io_read_stdin_lines pipes whole stdin, second read at EOF is empty" "$STDIN_GOT" "stdin_lines 3
stdin_line [alpha]
stdin_line [beta]
stdin_line [gamma]
stdin_again 0"
check_file "algo: merge sort/bounds/quickselect/prefix/heap/union-find/graph/KMP (Python oracle)" "$DIR/stdlib/algo.xp" "$DIR/stdlib/algo.expected"
check_file "algo2: max-heap/Bellman-Ford/Floyd-Warshall/A*/Kruskal/Prim/SCC (Python oracle)" "$DIR/stdlib/algo2.xp" "$DIR/stdlib/algo2.expected"
check_file "algo3: components/bipartite/bridges/articulation (brute-force oracle)" "$DIR/stdlib/algo3.xp" "$DIR/stdlib/algo3.expected"
check_file "csv: RFC 4180 parse/stringify/records + strict errors (Python csv oracle)" "$DIR/stdlib/csv_basic.xp" "$DIR/stdlib/csv_basic.expected"
check_file "regex Unicode: codepoint matching, \d\w\s tables, \u, \b, byte offsets" "$DIR/stdlib/regex_unicode.xp" "$DIR/stdlib/regex_unicode.expected"
check_file "regex: NFA matching/captures/classes/flags/replace/split + compile errors (Python re oracle)" "$DIR/stdlib/regex_basic.xp" "$DIR/stdlib/regex_basic.expected"
check_file "datetime: ISO 8601/offsets/weekday/arithmetic/durations + strict errors (Python datetime oracle)" "$DIR/stdlib/datetime_basic.xp" "$DIR/stdlib/datetime_basic.expected"
check_eq "ref/mut_ref identifier/field/closure arguments alias caller storage" "$(run "$DIR/stdlib/ref_field_args.xp")" "x=52 s=hi! vlen=1 pn=43 ps=hi!! pvlen=2"
check_eq "mutating method through ref field is XP3003" "$(err_code "$DIR/stdlib/ref_field_mutate.xp")" "XP3003"
check_file "json: parse/stringify/round-trip corpus (Python json oracle, 38 docs)" "$DIR/stdlib/json_docs.xp" "$DIR/stdlib/json_docs.expected"
check_file "json: accessors/builders/equality/number formatting (54 checks)" "$DIR/stdlib/json_access.xp" "$DIR/stdlib/json_access.expected"
check_file "json: error corpus — position + message per invalid document (31 cases)" "$DIR/stdlib/json_errors.xp" "$DIR/stdlib/json_errors.expected"
check_file "json: direct Vec<Json>/Map<str, Json> construction + navigation (natural representation)" "$DIR/stdlib/json_direct.xp" "$DIR/stdlib/json_direct.expected"
check_eq "json: option_unwrap_or/result_unwrap_or instantiate for Json (Json.Null/Json.Num fallback)" "$(run "$DIR/stdlib/json_unwrap_or.xp")" "null
{\"x\":42}
42
9"
check_eq "Map.get on a missing key: stdout stops at the panic" "$(run_stdout "$DIR/stdlib/collections_missing_key.xp")" "before"
check_eq "Map.get on a missing key: panic message on stderr"   "$(run_stderr "$DIR/stdlib/collections_missing_key.xp")" "panic: Map.get: key not present"
check_eq "Vec.get(len): stdout stops at the panic"            "$(run_stdout "$DIR/stdlib/vec_panic_get_len.xp")" "before"
check_eq "Vec.get(len): panic message on stderr"              "$(run_stderr "$DIR/stdlib/vec_panic_get_len.xp")" "panic: Vec.get: index out of range"
check_eq "Vec.get(-1): stdout stops at the panic"             "$(run_stdout "$DIR/stdlib/vec_panic_get_neg.xp")" "before"
check_eq "Vec.get(-1): panic message on stderr"               "$(run_stderr "$DIR/stdlib/vec_panic_get_neg.xp")" "panic: Vec.get: index out of range"
check_eq "Vec.pop() on empty: stdout stops at the panic"      "$(run_stdout "$DIR/stdlib/vec_panic_pop_empty.xp")" "before"
check_eq "Vec.pop() on empty: panic message on stderr"        "$(run_stderr "$DIR/stdlib/vec_panic_pop_empty.xp")" "panic: Vec.pop: empty Vec"
check_eq "Vec.remove_at(len): stdout stops at the panic"      "$(run_stdout "$DIR/stdlib/vec_panic_remove_at.xp")" "before"
check_eq "Vec.remove_at(len): panic message on stderr"        "$(run_stderr "$DIR/stdlib/vec_panic_remove_at.xp")" "panic: Vec.remove_at: index out of range"
check_eq "Vec.remove_at(-1): stdout stops at the panic"       "$(run_stdout "$DIR/stdlib/vec_panic_remove_at_neg.xp")" "before"
check_eq "Vec.remove_at(-1): panic message on stderr"         "$(run_stderr "$DIR/stdlib/vec_panic_remove_at_neg.xp")" "panic: Vec.remove_at: index out of range"
check_eq "Vec.set(len, x): stdout stops at the panic"         "$(run_stdout "$DIR/stdlib/vec_panic_set.xp")" "before"
check_eq "Vec.set(len, x): panic message on stderr"           "$(run_stderr "$DIR/stdlib/vec_panic_set.xp")" "panic: Vec.set: index out of range"
check_eq "v[len] indexing: stdout stops at the panic"         "$(run_stdout "$DIR/stdlib/vec_panic_index.xp")" "before"
check_eq "v[len] indexing: panic message on stderr"           "$(run_stderr "$DIR/stdlib/vec_panic_index.xp")" "panic: Vec.get: index out of range"
check_eq "v[-1] indexing: stdout stops at the panic"          "$(run_stdout "$DIR/stdlib/vec_panic_index_neg.xp")" "before"
check_eq "v[-1] indexing: panic message on stderr"            "$(run_stderr "$DIR/stdlib/vec_panic_index_neg.xp")" "panic: Vec.get: index out of range"
check_file "v[i] indexing in range is v.get(i), incl. float elements bound to a variable" "$DIR/stdlib/vec_index_inrange.xp" "$DIR/stdlib/vec_index_inrange.expected"
check_eq "[] indexing on a str receiver is an analyzer error" "$(err_code "$DIR/stdlib/vec_index_str.xp")" "XP2059"
check_eq "removed string-handle names are analyzer errors (no link)"   "$(err_code "$DIR/stdlib/collections_removed_nolink.xp")" "XP2002"
check_eq "removed string-handle names are analyzer errors (with link)" "$(err_code "$DIR/stdlib/collections_removed_link.xp")" "XP2002"
check_eq "collections helpers without ~link are analyzer errors"       "$(err_code "$DIR/stdlib/collections_nolink.xp")" "XP2002"
check_eq "float Map keys are XP2074 on every backend" "$(err_code "$DIR/stdlib/collections_float_key.xp")" "XP2074"
section "stdlib: composite collection elements (Option D boxing on LLVM; structural enum/forge keys; C++ value semantics at element boundaries)"
check_file "composite: Vec<forge> push/get/set/remove_at/pop + get-copy semantics" "$DIR/stdlib/composite_vec_forge.xp" "$DIR/stdlib/composite_vec_forge.expected"
check_file "composite: Vec<enum> + Vec<enum with forge payload>, probe readback" "$DIR/stdlib/composite_vec_enum.xp" "$DIR/stdlib/composite_vec_enum.expected"
check_file "composite: Vec<Option<int>> and Vec<Result<int, str>>" "$DIR/stdlib/composite_vec_option_result.xp" "$DIR/stdlib/composite_vec_option_result.expected"
check_file "composite: Vec<Vec<int>> value semantics (push/get/param deep copy) + forge with Vec field" "$DIR/stdlib/composite_nested.xp" "$DIR/stdlib/composite_nested.expected"
check_file "composite: Map<str, forge>, Map<str, enum>, Set<enum> (inline+bound), Set<forge>, Map<enum, int>" "$DIR/stdlib/composite_map_set.xp" "$DIR/stdlib/composite_map_set.expected"
check_file "composite: Vec<forge> across function boundaries (param copy, returned Vec)" "$DIR/stdlib/composite_fn_boundary.xp" "$DIR/stdlib/composite_fn_boundary.expected"
check_file "composite stress: 10000 Vec<forge> elements across reallocations (Python-oracle checksum)" "$DIR/stdlib/composite_stress_vec.xp" "$DIR/stdlib/composite_stress_vec.expected"
check_file "composite stress: Set<enum> 1000 structural inserts, dedup + remove" "$DIR/stdlib/composite_stress_set.xp" "$DIR/stdlib/composite_stress_set.expected"
check_eq "Vec<forge>.get(5): stdout stops at the panic" "$(run_stdout "$DIR/stdlib/composite_oob.xp")" "before"
check_eq "Vec<forge>.get(5): panic message on stderr"   "$(run_stderr "$DIR/stdlib/composite_oob.xp")" "panic: Vec.get: index out of range"

check_eq "top-level atom constants read from other pulses" "$(run "$DIR/stdlib/toplevel_const_atom.xp")" "100
100
10
2.5"
check_eq_only "llvm" "top-level const under an explicit main (LLVM global init; transpiler rejects this shape, XIL handles it separately)" "$(run "$DIR/stdlib/toplevel_const.xp")" "100
100
10
2.5"

section "Closures / function values (Stage 4: pulse(...) -> ... types, snapshot captures, shared-box mutation)"
check_eq "closures: bind/call, counter shared box, pass/return, annotated untyped params" "$(run "$DIR/closures/closures_basic.xp")" "42
1
2
3
0
20
42
101"
check_eq "closures: capture snapshot, Vec/forge/Map/enum storage, map/filter, generic higher-order, self capture" "$(run "$DIR/closures/closures_big.xp")" "$(cat "$DIR/closures/closures_big.expected")"
check_eq "closures: tuple element + destructure + element assignment" "$(run "$DIR/closures/closures_tuple.xp")" "42
40
41
30"
check_eq "nested tuple .0.0 + Vec-element .len() through tuple/Vec elements" "$(run "$DIR/parity/nested_tuple_vec_elem.xp")" "1
2
3
5
80
9
2
1
2
2
1
7"
check_eq "closures: realm pulse and assoc function as values" "$(run "$DIR/closures/closures_realm_assoc.xp")" "42
101"
check_eq "closures: forge field default capturing a global" "$(run "$DIR/closures/closures_field_default.xp")" "42
1"
check_eq "closures: sized numeric parameter/capture/return" "$(run "$DIR/closures/closures_sized.xp")" "210
42"
check_eq "closures: top-level closure with implicit main" "$(run "$DIR/closures/closures_toplevel.xp")" "42"
check_eq "closures: local closure shadows pulse; method wins over closure field" "$(run "$DIR/closures/closures_shadow_method.xp")" "40
42"
check_eq "mutating the iterated Vec directly is XP3008 (iterate a snapshot copy instead)" "$(err_code "$DIR/closures/for_vec_snapshot.xp")" "XP3008"
check_eq "closures: empty closure call stdout stops" "$(run_stdout "$DIR/closures/closures_empty.xp")" "1"
check_eq "closures: empty closure call panic message" "$(run_stderr "$DIR/closures/closures_empty.xp")" "panic: called an empty closure (it was never assigned a value)"
check_eq "closures: wrong arity is XP2004" "$(err_code "$DIR/closures/err_arity.xp")" "XP2004"
check_eq "closures: wrong argument type is XP2065" "$(err_code "$DIR/closures/err_arg_type.xp")" "XP2065"
check_eq "closures: wrong signature is XP2065" "$(err_code "$DIR/closures/err_signature.xp")" "XP2065"
check_eq "closures: untyped parameter is XP2060" "$(err_code "$DIR/closures/err_untyped.xp")" "XP2060"
check_eq "closures: calling a non-function is XP2003" "$(err_code "$DIR/closures/err_not_callable.xp")" "XP2003"
check_eq "closures: Map key is XP2064" "$(err_code "$DIR/closures/err_map_key.xp")" "XP2064"
check_eq "closures: beam closure is XP2067" "$(err_code "$DIR/closures/err_beam.xp")" "XP2067"
check_eq "closures: self-capture is XP2066" "$(err_code "$DIR/closures/err_self_capture.xp")" "XP2066"
check_eq "closures: top-level closure with explicit main is XP2061" "$(err_code "$DIR/closures/err_toplevel_main.xp")" "XP2061"
check_eq "closures: flux closure is XP2063" "$(err_code "$DIR/closures/err_flux_closure.xp")" "XP2063"
check_eq "closures: generic pulse as value is XP2068" "$(err_code "$DIR/closures/err_generic_value.xp")" "XP2068"
check_eq "closures: generic type parameter bound by closure annotation/body return" "$(run "$DIR/closures/generic_closure_infer.xp")" "42
42
n=3
4
21
42"
check_eq "closures: annotated parameter shape mismatch is XP2065" "$(err_code "$DIR/closures/err_generic_closure_shape.xp")" "XP2065"
check_eq "closures: generic method parameter bound by closure annotation/body return" "$(run "$DIR/closures/generic_method_closure_infer.xp")" "n=41
42
42
hi
42
s41"
check_eq "closures: generic method conflicting argument is XP2013" "$(err_code "$DIR/closures/err_generic_method_conflict.xp")" "XP2013"
check_eq "closures: generic method annotated shape mismatch is XP2065" "$(err_code "$DIR/closures/err_generic_method_shape.xp")" "XP2065"
check_eq "closures: generic associated-function parameter bound by closure annotation/body return" "$(run "$DIR/closures/generic_assoc_closure_infer.xp")" "42
n=41
hi
41
42
41
hi
42
43
leo
7
hi
9
exp"
check_eq "closures: generic associated-function conflicting argument is XP2013" "$(err_code "$DIR/closures/err_generic_assoc_conflict.xp")" "XP2013"
check_eq "closures: generic associated-function annotated shape mismatch is XP2065" "$(err_code "$DIR/closures/err_generic_assoc_shape.xp")" "XP2065"

section "Stage 5: memory safety + diagnostics (probe patterns, panic parity, teaching errors, allocation loops)"
check_eq "probe: bool patterns diverge true/false" "$(run "$DIR/stage5/probe_bool.xp")" "yes"
check_eq "probe: negative and char patterns" "$(run "$DIR/stage5/probe_neg_char.xp")" "neg
aye"
check_eq "div by zero: panic message" "$(run_stderr "$DIR/stage5/div_zero.xp")" "panic: division by zero"
check_eq "mod by zero: panic message" "$(run_stderr "$DIR/stage5/mod_zero.xp")" "panic: division by zero"
check_eq "INT_MIN / -1: panic message" "$(run_stderr "$DIR/stage5/div_overflow.xp")" "panic: division overflow"
check_eq "allocation loops: Vec/boxed forge/closure/str totals" "$(run "$DIR/stage5/memory_loops.xp")" "500000
100000
200010000
320000"
check_eq "generic mismatched arg is XP2013" "$(err_code "$DIR/stage5/err_generic_mismatch.xp")" "XP2013"
check_eq "Vec<str> where Vec<int> expected is XP2065" "$(err_code "$DIR/stage5/err_vec_mismatch.xp")" "XP2065"
check_eq "enum inside pulse is XP2070" "$(err_code "$DIR/stage5/err_enum_in_pulse.xp")" "XP2070"
check_eq "forge inside pulse is XP2070" "$(err_code "$DIR/stage5/err_forge_in_pulse.xp")" "XP2070"
check_eq "pulse inside pulse is XP2070" "$(err_code "$DIR/stage5/err_pulse_in_pulse.xp")" "XP2070"
check_eq "use after own move is XP3001" "$(err_code "$DIR/stage5/err_use_after_move.xp")" "XP3001"
check_eq "field alias double borrow is XP3002"            "$(err_code "$DIR/stage5/err_field_alias_borrow.xp")"       "XP3002"
check_eq "beaming a Vec is XP2073, not a raw backend error" "$(err_code "$DIR/stage5/err_beam_aggregate.xp")"          "XP2073"
check_eq "move of loop-external value in loop is XP3004"  "$(err_code "$DIR/stage5/err_move_in_loop.xp")"             "XP3004"
check_eq "double mut_ref borrow is XP3002" "$(err_code "$DIR/stage5/err_double_mut_borrow.xp")" "XP3002"
check_eq "mutating field through ref is XP3003" "$(err_code "$DIR/stage5/err_ref_field_mutate.xp")" "XP3003"
check_eq "mutating Vec through ref is XP3003" "$(err_code "$DIR/stage5/err_ref_vec_mutate.xp")" "XP3003"
check_eq "unknown Vec method is XP2019" "$(err_code "$DIR/stage5/err_unknown_vec_method.xp")" "XP2019"
check_eq "unknown Map method is XP2019" "$(err_code "$DIR/stage5/err_unknown_map_method.xp")" "XP2019"
check_eq "unknown forge field is XP2019" "$(err_code "$DIR/stage5/err_unknown_field.xp")" "XP2019"
check_eq "missing ~link names the module (XP2002)" "$(err_code "$DIR/stage5/err_missing_link.xp")" "XP2002"
check_eq "~link typo near stdlib module is XP2071" "$(err_code "$DIR/stage5/err_link_typo.xp")" "XP2071"
check_eq "package ~link names are left alone" "$(run "$DIR/stage5/package_links.xp")" "1"
check_eq "malformed f-string interpolation is XP1000" "$(err_code "$DIR/stage5/err_fstring_bad_interp.xp")" "XP1000"
check_eq "--explain XP3001 prints the move explanation" "$("$XPHAGE" --explain XP3001 2>/dev/null | head -1)" "error[XP3001]: use of moved value"
check_eq "returning a ref to a local is XP3005" "$(err_code "$DIR/stage5/err_return_ref_local.xp")" "XP3005"
check_eq "returning a ref to a parameter is fine" "$(run "$DIR/stage5/ref_return_param.xp")" "7"
check_eq "forwarded ref to a local is XP3005" "$(err_code "$DIR/stage7/err_forwarded_ref_local.xp")" "XP3005"
check_eq "forwarded ref through a binding is XP3005" "$(err_code "$DIR/stage7/err_forwarded_ref_binding.xp")" "XP3005"
check_eq "returning a ref to a by-value parameter copy is XP3005" "$(err_code "$DIR/stage7/err_return_ref_byval_param.xp")" "XP3005"
check_eq "forwarded ref to a parameter is fine" "$(run "$DIR/stage7/ref_forwarded_param.xp")" "9
9"
check_eq "same-index double borrow v[i]/v[i] is XP3002" "$(err_code "$DIR/stage7/err_borrow_same_index.xp")" "XP3002"
check_eq "displaced-element churn totals" "$(run "$DIR/stage7/displaced_churn.xp")" "52000"
check_eq "Vec Map key is XP2074" "$(err_code "$DIR/stage5/err_map_vec_key.xp")" "XP2074"
check_eq "float Set element is XP2074" "$(err_code "$DIR/stage5/err_set_float_elem.xp")" "XP2074"
check_eq "tuple index out of range is XP2075" "$(err_code "$DIR/stage5/err_tuple_index.xp")" "XP2075"
check_eq "extern closure shape is XP2076" "$(err_code "$DIR/stage5/err_extern_closure.xp")" "XP2076"
check_eq "--explain XP3005 prints the dangling-ref explanation" "$("$XPHAGE" --explain XP3005 2>/dev/null | head -1)" "error[XP3005]: returning a ref to a local value"
check_eq "aggregate ordering forge/enum/Vec all operators" "$(run "$DIR/stage8/agg_ordering.xp")" "true
true
true
false
true
true
true
true
true
true
true"
check_eq "composite keys with str inside hash by content" "$(run "$DIR/stage8/composite_keys.xp")" "10
true
false
2
11
7
false
5
false
true
false
1
42"
check_eq "chained calls + get() receiver copy semantics" "$(run "$DIR/stage8/chained_copy.xp")" "84
3
4
3
11
11"
check_eq "enum named Tag" "$(run "$DIR/stage8/enum_tag.xp")" "x
true"
check_eq "forge key with float field is XP2074" "$(err_code "$DIR/stage8/err_key_forge_float.xp")" "XP2074"
check_eq "forge Set element with Vec field is XP2074" "$(err_code "$DIR/stage8/err_key_forge_vec.xp")" "XP2074"
check_eq "generic-instantiated Vec key is XP2074" "$(err_code "$DIR/stage8/err_generic_key_vec.xp")" "XP2074"
check_eq "tri-modular signature in .xh + body in .xp0" "$(run "$DIR/stage8/sigsplit/sig.xh" "$DIR/stage8/sigsplit/sig.xp0")" "hi nahid
21
n"
check_eq "signature/body mismatch is XP2021" "$(err_code "$DIR/stage8/sigmismatch/sig.xh" "$DIR/stage8/sigmismatch/sig.xp0")" "XP2021"
check_eq "--explain XP2021 prints the signature explanation" "$("$XPHAGE" --explain XP2021 2>/dev/null | head -1)" "error[XP2021]: signature does not match its definition"
check_eq "typed Echo str/float/bool + cancellation" "$(run "$DIR/stage9/echo_typed.xp")" "hello echo
hello echo
9.75
true
true
cancelled"
check_eq "EchoAgg<T> aggregate results (Vec/forge/Map, wait-twice independent)" "$(run "$DIR/stdlib/echo_agg.xp")" "2
hello
3
2
7
pt
2
22
true
42
done"
check_eq "cookies: jar store/header/domain/path/expiry + RFC6455 accept key" "$(run "$DIR/stage9/cookies.xp")" "seen 2 len 2
sid=abc; theme=dark
sid=abc
sid=abc; theme=dark
after delete len 1

id=42 d=example.test secure=true ss=Lax exp=1445412480
hdr len 70 prefix Set-Cookie: 
s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
check_eq "HTTP keep-alive: framed responses, cookie carried, close reported" "$(run "$DIR/stage9/http_keepalive.xp")" "r1 200 [first /one] closed=false
r2 200 [second] closed=false
r3 200 [third /three cookie_ok=true] closed=true
r4 err 12 connection_closed"
check_eq "WebSocket loopback: text/binary/large/ping-pong/close" "$(run "$DIR/stage9/ws_loopback.xp")" "srv path /chat
c1 op1 [echo:5]
c2 op2 [hello]
c3 op1 [echo:200]
c4 op1 [echo:70000]
c5 op10 [pingdata]
srv close len 5"
check_eq "gfx text/image/audio headless exact pixels when SDL2 present" "$(run "$DIR/stage9/gfx_media.xp" | grep -E '^(width|media-ok|absent|audio)' | sed -E 's/^audio.*/audio-ok/; s/^(media-ok|absent)$/media-path-ok/')" "width 34 68 height 18
media-path-ok
audio-ok"


section "Stage 6: crypt stdlib + existing gaps (char methods, chained calls, probe bindings, enum/forge ==, f-string Map key, float %, mutable globals)"
check_eq "crypt: hash/HMAC/encoding published vectors + hash_file" "$(run "$DIR/stage6/crypt_hash_encoding.xp")" "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f
a9993e364706816aba3e25717850c26c9cd0d89d
900150983cd24fb0d6963f7d28e17f72
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
f7bc83f430538424b13298e6aa6fb143ef4d59a14946175997479dbc2d1a3cd8
aGVsbG8gd29ybGQ/
hello world?

-__-
fbfffe
4142
AB
MZXW6YTBOI======
MY======
ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
check_eq "crypt: AES-256-GCM deterministic ct, Ed25519/X25519 RFC vectors + roundtrips" "$(run "$DIR/stage6/crypt_aes_ed_x25519.xp")" "2f67ba77aac5a37efe61f0e8dc7abfa1a38b937a4621f681b53acad54a
hello aes gcm
0
0
64
24
64
true
64
64
128
true
false
false
false
4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742
true"
check_eq "crypt: RSA OAEP/PSS roundtrips, PEM shapes" "$(run "$DIR/stage6/crypt_rsa.xp")" "2048
-----BEGIN PUBLIC KEY-----
-----BEGIN PRIVATE KEY-----
512
secret message
512
true
false
false"
check_eq "crypt: secure random shapes, rand_int range, UUID v4/v7" "$(run "$DIR/stage6/crypt_random_uuid.xp")" "32
0
43
5
true
36
4
36
7"
check_eq "char-receiver instance methods (impl char)" "$(run "$DIR/stage6/char_methods.xp")" "true
false
!
qq"
check_eq "chained method calls on call results" "$(run "$DIR/stage6/chained_calls.xp")" "2
3
5
2
21
42
21"
check_eq "str/int method calls on probe bindings" "$(run "$DIR/stage6/probe_binding_methods.xp")" "5
el
104
42
5"
check_eq "single-expression probe arm with user-pulse call" "$(run "$DIR/stage6/probe_single_expr.xp")" "show=7
two
done"
check_eq "structural ==/!= enum/forge/Vec/Map/Set/recursive Json" "$(run "$DIR/stage6/enum_forge_eq.xp")" "true
true
true
false
true
true
true
true
true
true
true
true
true
true
false"
check_eq "f-string Map key + Set identity/dedup" "$(run "$DIR/stage6/fstring_map_key_set.xp")" "42
true
1
2
true
2
true"
check_eq "float % fmod + mutable top-level shadow globals" "$(run "$DIR/stage6/float_mod_global_shadow.xp")" "1.5
-1.5
1.5
12
hi"
check_eq "ai declared-only call is XP2072" "$(err_code "$DIR/stage6/err_ai_declared_only.xp")" "XP2072"
check_eq "removed crypt argon2 is XP2002 (not declared)" "$(err_code "$DIR/stage6/err_crypt_removed.xp")" "XP2002"
check_eq "--explain XP2072 prints the declared-only explanation" "$("$XPHAGE" --explain XP2072 2>/dev/null | head -1)" "error[XP2072]: declared-only stdlib module function"

section "Task: OS-thread concurrency (spawn/join, bounded channel, atomic, mutex)"
check_eq "task spawn/join, snapshot+str capture, spawn-many, task_map_int" "$(run "$DIR/task/task_basic.xp")" "42
42
11
99
6
105
385
30
0"
check_eq "task channel: bounded producer/consumer, close+drain, many producers" "$(run "$DIR/task/task_channel.xp")" "55
0
-1
5050
100
-2"
check_eq "task atomic contention + swap/cas, mutex-guarded read-modify-write" "$(run "$DIR/task/task_sync.xp")" "8000
8000
true
false
25
1
2001
2001"
check_eq "task concurrent crypt: per-task result slots, known SHA-256 vectors" "$(run "$DIR/task/task_concurrent_stdlib.xp")" "3"
check_eq "task double join panics by name" "$(run_stderr "$DIR/task/task_panic_double_join.xp")" "panic: task_join: unknown or already-joined task handle"
check_eq "task send on closed channel panics by name" "$(run_stderr "$DIR/task/task_panic_send_closed.xp")" "panic: task_send: channel is closed"
check_eq "task recursive mutex lock panics by name" "$(run_stderr "$DIR/task/task_panic_recursive_mutex.xp")" "panic: task_with_lock: mutex already held by this task (task mutexes are not recursive)"
check_eq "echo poll/wait/cancel (cooperative, deterministic)" "$(run "$DIR/task/task_echo.xp")" "false
true
-7
true
-7
false
42
true
5
5"

section "Gfx: SDL2/OpenGL runtime-loaded (color/projection helpers, headless dummy-driver drawing)"
check_eq "gfx color packing/clamping, projection math, no-window safety" "$(run "$DIR/gfx/gfx_helpers.xp")" "4286578943
4278190335
10
20
30
40
4278190335
4294967295
185
95
172.5
false
-1
helpers-ok"
check_eq "gfx headless draw: exact pixels when SDL2 present, honest absent path otherwise" "$(run "$DIR/gfx/gfx_draw.xp" | sed -E 's/^(drawn-ok|absent)$/gfx-path-ok/')" "gfx-path-ok"
check_eq "gfx Vulkan: enumeration+compute exact when a driver exists, honest absent path otherwise" "$(run "$DIR/gfx/gfx_vulkan.xp" | sed -E 's/^(vk-ok|vk-absent)$/vk-path-ok/')" "vk-path-ok"

section "Memory safety depth (Stage 2: realm siblings, aggregate flux, escape copies, deterministic free shapes)"
check_eq "realm siblings: same-name const/forge/impl, qualified enum + impl outside, realm flux" "$(run "$DIR/memory/realm_siblings.xp")" "10
20
3
6
6
12
9
0
3
2
5
geo
1"
check_eq "aggregate flux globals (Vec + forge + computed scalar)" "$(run "$DIR/memory/flux_aggregate.xp")" "2
5
5
hi
42"
check_eq "escape copies: field/global/capture/by-value copy, ref-to-field return" "$(run "$DIR/memory/escape_copies.xp")" "1
1
11
3
2
1"
check_eq "Map clone independence, get/index receiver copy, remove/clear" "$(run "$DIR/memory/map_clone_remove.xp")" "1
1
2
1
0
0
1
0
1
1"
check_eq "temporary shapes: concat, by-value/ref/own fresh arg, receiver, condition, direct probe" "$(run "$DIR/memory/temp_shapes.xp")" "literal
1
1
1
1
1
x
2"
check_eq "XP3006 own from ref parameter" "$(err_code "$DIR/memory/err_own_ref.xp")" "XP3006"
check_eq "XP3006 own from field of ref parameter" "$(err_code "$DIR/memory/err_own_field.xp")" "XP3006"
check_eq "XP3006 returning borrowed value as own" "$(err_code "$DIR/memory/err_own_return.xp")" "XP3006"
check_eq "XP3005 returning ref to local field" "$(err_code "$DIR/memory/err_return_local_field.xp")" "XP3005"
check_eq "XP3007 stored ref forge field" "$(err_code "$DIR/memory/err_stored_ref_field.xp")" "XP3007"
check_eq "XP3007 stored ref enum payload" "$(err_code "$DIR/memory/err_stored_ref_enum.xp")" "XP3007"
check_eq "XP3007 stored ref Vec element" "$(err_code "$DIR/memory/err_stored_ref_vec.xp")" "XP3007"
check_eq "XP3007 stored mut_ref nested in Map value" "$(err_code "$DIR/memory/err_stored_ref_map.xp")" "XP3007"
check_eq "XP3007 stored ref flux" "$(err_code "$DIR/memory/err_stored_ref_flux.xp")" "XP3007"
check_eq "XP3007 stored ref tuple element" "$(err_code "$DIR/memory/err_stored_ref_tuple.xp")" "XP3007"
check_eq "XP3006 own from local ref binding" "$(err_code "$DIR/memory/err_own_ref_binding.xp")" "XP3006"
check_eq "XP3006 own binding from local mut_ref binding" "$(err_code "$DIR/memory/err_own_mut_ref_binding.xp")" "XP3006"
check_eq "XP3006 returning local ref binding as own" "$(err_code "$DIR/memory/err_own_ref_binding_return.xp")" "XP3006"
check_eq "stored own + closure taking ref + copy into own are fine" "$(run "$DIR/memory/stored_own_and_fn.xp")" "1
1
1
1"
check_eq "--explain XP3007 prints the stored-borrow explanation" "$("$XPHAGE" --explain XP3007 2>/dev/null | head -1)" "error[XP3007]: stored borrow: \`ref\`/\`mut_ref\` cannot be stored"

section "Lysogen Phase 1: proof foundation (summaries, qualifier lattice, invalidation)"
check_eq "Lysogen capture of ref parameter snapshots by value" "$(run "$DIR/memory/lys_capture_ref.xp")" "2"
check_eq "Lysogen capture of mut_ref parameter snapshots, caller untouched" "$(run "$DIR/memory/lys_capture_mut_ref.xp")" "23
1"
check_eq "Lysogen move inside closure does not poison outer local" "$(run "$DIR/memory/lys_capture_move_snapshot.xp")" "1
1
1"
check_eq "Lysogen qualifier downgrade own/mut_ref to ref is fine" "$(run "$DIR/memory/lys_qualifier_downgrade.xp")" "1
1"
check_eq "Lysogen summary pick(a,b) returning b + global return are not XP3005" "$(run "$DIR/memory/lys_summary_pick_global.xp")" "1
1"
check_eq "Lysogen summary recursion converges" "$(run "$DIR/memory/lys_summary_recursion.xp")" "1"
check_eq "Lysogen method provenance resolves receiver type" "$(run "$DIR/memory/lys_method_provenance.xp")" "1"
check_eq "Lysogen partial move leaves other fields usable" "$(run "$DIR/memory/lys_partial_other_field.xp")" "1
2"
check_eq "Lysogen partial move place reinitialised by assignment" "$(run "$DIR/memory/lys_partial_move_reassign.xp")" "1
1
0"
check_eq "Lysogen iterating a snapshot while mutating the original is fine" "$(run "$DIR/memory/lys_iter_snapshot_ok.xp")" "3
4
2"
check_eq "Lysogen return branch move does not poison join" "$(run "$DIR/memory/lys_terminator_join.xp")" "2
2"
check_eq "Lysogen generic own T with T=int copies, does not move" "$(run "$DIR/memory/lys_generic_own_scalar.xp")" "1
41"
check_eq "Lysogen beam of ref scalars" "$(run "$DIR/memory/lys_beam_ref_scalar.xp")" "7
hi
true"
check_eq "Lysogen ref passed to mut_ref parameter is XP3003" "$(err_code "$DIR/memory/err_lys_ref_to_mut_ref_call.xp")" "XP3003"
check_eq "Lysogen ref returned as mut_ref is XP3003" "$(err_code "$DIR/memory/err_lys_ref_to_mut_ref_return.xp")" "XP3003"
check_eq "Lysogen mut_ref binding from ref is XP3003" "$(err_code "$DIR/memory/err_lys_ref_to_mut_ref_binding.xp")" "XP3003"
check_eq "Lysogen mut_ref assignment from ref is XP3003" "$(err_code "$DIR/memory/err_lys_ref_to_mut_ref_assign.xp")" "XP3003"
check_eq "Lysogen mutating method on ref receiver is XP3003" "$(err_code "$DIR/memory/err_lys_mutating_method_ref.xp")" "XP3003"
check_eq "Lysogen self-field builtin mutation on ref receiver is XP3003" "$(err_code "$DIR/memory/err_lys_mutating_self_builtin_ref.xp")" "XP3003"
check_eq "Lysogen summary pick(a,b) returning a from local is XP3005" "$(err_code "$DIR/memory/err_lys_summary_pick_local.xp")" "XP3005"
check_eq "Lysogen method returning ref to self field of local is XP3005" "$(err_code "$DIR/memory/err_lys_method_provenance_local.xp")" "XP3005"
check_eq "Lysogen container round-trip borrow of local is XP3005" "$(err_code "$DIR/memory/err_lys_container_roundtrip.xp")" "XP3005"
check_eq "Lysogen returning ref to element copy is XP3005" "$(err_code "$DIR/memory/err_lys_return_element_ref.xp")" "XP3005"
check_eq "Lysogen element copy of borrowed container moves into own" "$(run "$DIR/memory/lys_container_copy_own.xp")" "2
1"
check_eq "Lysogen own binding moves source, reuse is XP3001" "$(err_code "$DIR/memory/err_lys_own_binding_move.xp")" "XP3001"
check_eq "Lysogen own binding of loop-external value in loop is XP3004" "$(err_code "$DIR/memory/err_lys_own_binding_loop.xp")" "XP3004"
check_eq "Lysogen own field spawn from borrowed is XP3006" "$(err_code "$DIR/memory/err_lys_own_field_spawn.xp")" "XP3006"
check_eq "Lysogen own field assignment from borrowed is XP3006" "$(err_code "$DIR/memory/err_lys_own_field_assign.xp")" "XP3006"
check_eq "Lysogen own enum payload from borrowed is XP3006" "$(err_code "$DIR/memory/err_lys_own_enum_payload.xp")" "XP3006"
check_eq "Lysogen partial field move reuse is XP3001" "$(err_code "$DIR/memory/err_lys_partial_field_reuse.xp")" "XP3001"
check_eq "Lysogen partial index move reuse is XP3001" "$(err_code "$DIR/memory/err_lys_partial_index_reuse.xp")" "XP3001"
check_eq "Lysogen move in while condition is XP3004" "$(err_code "$DIR/memory/err_lys_while_condition_move.xp")" "XP3004"
check_eq "Lysogen generic own T with T=Vec moves, reuse is XP3001" "$(err_code "$DIR/memory/err_lys_generic_own_vec.xp")" "XP3001"
check_eq "Lysogen borrowed alias via ref binding is XP3002" "$(err_code "$DIR/memory/err_lys_alias_ref_binding.xp")" "XP3002"
check_eq "Lysogen borrowed alias of parameter via ref binding is XP3002" "$(err_code "$DIR/memory/err_lys_alias_param_binding.xp")" "XP3002"
check_eq "Lysogen receiver alias c.add_other(c) is XP3002" "$(err_code "$DIR/memory/err_lys_alias_receiver.xp")" "XP3002"
check_eq "Lysogen index element as mut_ref is XP3003" "$(err_code "$DIR/memory/err_lys_index_mut_ref.xp")" "XP3003"
check_eq "Lysogen mutating container while iterating it is XP3008" "$(err_code "$DIR/memory/err_lys_iter_mutate.xp")" "XP3008"
check_eq "Lysogen mutating Map while iterating keys() is XP3008" "$(err_code "$DIR/memory/err_lys_iter_map_keys_mutate.xp")" "XP3008"
check_eq "Lysogen use of borrow after origin moved is XP3008" "$(err_code "$DIR/memory/err_lys_borrow_invalidated.xp")" "XP3008"
check_eq "Lysogen for over Map is XP2078" "$(err_code "$DIR/memory/err_lys_for_map.xp")" "XP2078"
check_eq "Lysogen for over Set is XP2078" "$(err_code "$DIR/memory/err_lys_for_set.xp")" "XP2078"
check_eq "Lysogen for over str is XP2078" "$(err_code "$DIR/memory/err_lys_for_str.xp")" "XP2078"
check_eq "Lysogen for over int is XP2078" "$(err_code "$DIR/memory/err_lys_for_int.xp")" "XP2078"
check_eq "Lysogen probe payload into own is XP3006" "$(err_code "$DIR/memory/err_lys_probe_payload_own.xp")" "XP3006"
check_eq "Lysogen for element into own is XP3006" "$(err_code "$DIR/memory/err_lys_for_element_own.xp")" "XP3006"
check_eq "--explain XP3008 prints the invalidation explanation" "$("$XPHAGE" --explain XP3008 2>/dev/null | head -1)" "error[XP3008]: invalidated borrow or container iteration"
check_eq "--explain XP2078 prints the for-iterable explanation" "$("$XPHAGE" --explain XP2078 2>/dev/null | head -1)" "error[XP2078]: for loop over a non-iterable value"
check_eq "Lysogen flux global in closure is live, not snapshot" "$(run "$DIR/memory/lys_flux_live_closure.xp")" "2
2
3"
check_eq "Lysogen for over flux Vec" "$(run "$DIR/memory/lys_flux_vec_for.xp")" "42"
check_eq "Lysogen non-mutating method on ref receiver" "$(run "$DIR/memory/lys_ref_receiver_method.xp")" "42"
check_eq "Lysogen flux in forge field-default closure is live" "$(run "$DIR/memory/lys_flux_field_default.xp")" "42
102"

section "Lysogen Phase 2: capsule ownership (arena region, XP3009 escape)"
check_eq "capsule basic: arena block, scalar + str-append out, break crossing" "$(run "$DIR/memory/capsule_basic.xp")" "nahid+aeon
10
nahid+aeon
frame
10"
check_eq "capsule nested/loop/closure/forge/Map/Set, continue + return crossing" "$(run "$DIR/memory/capsule_nested_loop.xp")" "13
16
outer-inner
outer"
check_eq "XP3009 aggregate assigned out of capsule" "$(err_code "$DIR/memory/err_capsule_assign.xp")" "XP3009"
check_eq "XP3009 aggregate returned from capsule" "$(err_code "$DIR/memory/err_capsule_return.xp")" "XP3009"
check_eq "XP3009 aggregate pushed into outer container" "$(err_code "$DIR/memory/err_capsule_push.xp")" "XP3009"
check_eq "XP3009 aggregate passed to storing pulse" "$(err_code "$DIR/memory/err_capsule_store_call.xp")" "XP3009"
check_eq "XP3009 aggregate passed to extern (FFI escape)" "$(err_code "$DIR/memory/err_capsule_extern.xp")" "XP3009"
check_eq "XP3009 aggregate passed to task_spawn" "$(err_code "$DIR/memory/err_capsule_task.xp")" "XP3009"
check_eq "XP3009 aggregate assigned to outer-capsule binding" "$(err_code "$DIR/memory/err_capsule_nested_assign.xp")" "XP3009"
check_eq "XP3009 closure assigned out of capsule" "$(err_code "$DIR/memory/err_capsule_closure_escape.xp")" "XP3009"
check_eq "--explain XP3009 prints the capsule explanation" "$("$XPHAGE" --explain XP3009 2>/dev/null | head -1)" "error[XP3009]: aggregate escapes its capsule"
check_eq "--allocation-report classifies capsule bindings" "$("$XPHAGE" --allocation-report "$DIR/memory/capsule_basic.xp" 2>/dev/null | grep -c "capsule  -> arena")" "3"
check_eq "auto-capsule loop churn output matches heap; escape shape not placed" "$(run "$DIR/memory/auto_capsule_loop.xp")" "1750
3
kept"
check_eq "--allocation-report shows exactly one auto-capsule placement" "$("$XPHAGE" --allocation-report "$DIR/memory/auto_capsule_loop.xp" 2>/dev/null | grep -c "auto-capsule:")" "1"
check_eq "region polymorphism: helper/method in two capsules + auto-capsule loop" "$(run "$DIR/memory/region_poly.xp")" "17
18
3
2
190"
check_eq "XP3009 capsule aggregate to forwarded closure with no region summary" "$(err_code "$DIR/memory/err_capsule_unknown_call.xp")" "XP3009"
check_eq "region inference: let-bound non-storing closure reads capsule aggregate" "$(run "$DIR/memory/region_closure.xp")" "1
1
2"
check_eq "XP3009 capsule aggregate to storing summarised closure" "$(err_code "$DIR/memory/err_capsule_closure_storing.xp")" "XP3009"
check_eq "region inference: reassigned closure installs summary" "$(run "$DIR/memory/region_closure_reassigned.xp")" "2"
check_eq "region inference: closure field reads capsule aggregate" "$(run "$DIR/memory/region_closure_field.xp")" "1
1"
check_eq "XP3009 capsule aggregate to storing closure field" "$(err_code "$DIR/memory/err_capsule_closure_field_storing.xp")" "XP3009"
check_eq "region inference: reassigned closure field installs summary" "$(run "$DIR/memory/region_closure_field_reassigned_ok.xp")" "2"
check_eq "region inference: closure forwarded through parameter reads capsule aggregate" "$(run "$DIR/memory/region_closure_param.xp")" "1
1
1"
check_eq "XP3009 capsule aggregate via storing forwarded closure" "$(err_code "$DIR/memory/err_capsule_closure_param_storing.xp")" "XP3009"
check_eq "XP3009 capsule aggregate via unknown forwarded closure" "$(err_code "$DIR/memory/err_capsule_closure_param_unknown.xp")" "XP3009"
check_eq "region inference: returned closure reads capsule aggregate" "$(run "$DIR/memory/region_closure_return.xp")" "1
1
1"
check_eq "XP3009 capsule aggregate to storing returned closure" "$(err_code "$DIR/memory/err_capsule_closure_return_storing.xp")" "XP3009"
check_eq "XP3009 capsule aggregate to mixed-return closure with no summary" "$(err_code "$DIR/memory/err_capsule_closure_return_mixed.xp")" "XP3009"
check_eq "region inference: closure field return reads capsule aggregate" "$(run "$DIR/memory/region_closure_field_return.xp")" "1
1
1
1"
check_eq "XP3009 capsule aggregate to storing closure field return" "$(err_code "$DIR/memory/err_capsule_closure_field_return_storing.xp")" "XP3009"
check_eq "region inference: closure parameter-field return reads capsule aggregate" "$(run "$DIR/memory/region_closure_param_field.xp")" "1
1
1
2"
check_eq "XP3009 capsule aggregate to storing closure parameter-field return" "$(err_code "$DIR/memory/err_capsule_closure_param_field_storing.xp")" "XP3009"
check_eq "region inference: closure self-field return reads capsule aggregate" "$(run "$DIR/memory/region_closure_self_field.xp")" "1
1
1
1"
check_eq "XP3009 capsule aggregate to storing closure self-field return" "$(err_code "$DIR/memory/err_capsule_closure_self_field_storing.xp")" "XP3009"
check_eq "region inference: closure field-of-field return reads capsule aggregate" "$(run "$DIR/memory/region_closure_field_of_field.xp")" "1
1
1
1
2"
check_eq "XP3009 capsule aggregate to storing closure field-of-field return" "$(err_code "$DIR/memory/err_capsule_closure_field_of_field_storing.xp")" "XP3009"
check_eq "region inference: reassigned nested field installs summary" "$(run "$DIR/memory/region_closure_nested_reassigned_ok.xp")" "1"
check_eq "region inference: returned receiver closure field reads capsule aggregate" "$(run "$DIR/memory/region_closure_returned_receiver.xp")" "1
1
1
1
1
1
2
1"
check_eq "XP3009 capsule aggregate to storing returned-receiver closure field" "$(err_code "$DIR/memory/err_capsule_closure_returned_receiver_storing.xp")" "XP3009"
check_eq "XP3009 mixed return paths lose returned-receiver summary" "$(err_code "$DIR/memory/err_capsule_closure_returned_receiver_mixed.xp")" "XP3009"
check_eq "bare self is the receiver value; self places reach the object" "$(run "$DIR/memory/self_value_place.xp")" "41
41
43
43
1
1
0
0
0"
check_eq "region inference: deep closure field chain reads capsule aggregate" "$(run "$DIR/memory/region_closure_deep_field.xp")" "1
1
1
1
1
1
1
1
1
1"
check_eq "XP3009 capsule aggregate to storing deep closure field" "$(err_code "$DIR/memory/err_capsule_closure_deep_field_storing.xp")" "XP3009"
check_eq "region inference: Vec-element closure chain reads capsule aggregate" "$(run "$DIR/memory/region_closure_vec_elem.xp")" "1
1
1
1"
check_eq "XP3009 capsule aggregate to storing Vec-element closure" "$(err_code "$DIR/memory/err_capsule_closure_vec_elem_storing.xp")" "XP3009"
check_eq "XP3009 mixed Vec elements lose element closure summary" "$(err_code "$DIR/memory/err_capsule_closure_vec_elem_mixed.xp")" "XP3009"
check_eq "region inference: tuple-element closure chain reads capsule aggregate" "$(run "$DIR/memory/region_closure_tuple_elem.xp")" "1
1
1
1
1
7"
check_eq "XP3009 capsule aggregate to storing tuple-element closure" "$(err_code "$DIR/memory/err_capsule_closure_tuple_elem_storing.xp")" "XP3009"
check_eq "region inference: Map-value closure chain reads capsule aggregate" "$(run "$DIR/memory/region_closure_map_elem.xp")" "true
2
2
1
1
1
1"
check_eq "XP3009 capsule aggregate to storing Map-value closure" "$(err_code "$DIR/memory/err_capsule_closure_map_elem_storing.xp")" "XP3009"
check_eq "XP3009 mixed Map values lose element closure summary" "$(err_code "$DIR/memory/err_capsule_closure_map_elem_mixed.xp")" "XP3009"
check_eq "region inference: Map values()-element closure chain reads capsule aggregate" "$(run "$DIR/memory/region_closure_map_values.xp")" "2
1
1
1
1"
check_eq "XP3009 capsule aggregate to storing Map values()-element closure" "$(err_code "$DIR/memory/err_capsule_closure_map_values_storing.xp")" "XP3009"
check_eq "XP3009 pushing storing handler into values() snapshot loses summary" "$(err_code "$DIR/memory/err_capsule_closure_map_values_mixed.xp")" "XP3009"
check_eq "region inference: nested Map values()-element closure chain reads capsule aggregate" "$(run "$DIR/memory/region_closure_map_values_nested.xp")" "2
1
1
1
1
1"
check_eq "XP3009 capsule aggregate to storing nested Map values()-element closure" "$(err_code "$DIR/memory/err_capsule_closure_map_values_nested_storing.xp")" "XP3009"
check_eq "XP3009 disagreeing inner Maps lose nested values() summary" "$(err_code "$DIR/memory/err_capsule_closure_map_values_nested_mixed.xp")" "XP3009"
check_eq "XP3009 element field assignment drops Vec-element closure summary" "$(err_code "$DIR/memory/err_capsule_closure_vec_elem_field_assign.xp")" "XP3009"
check_eq "XP3009 branch-reassigned closure loses region summary at join" "$(err_code "$DIR/memory/err_capsule_closure_branch_reassign.xp")" "XP3009"
check_eq "XP3009 method storing self on capsule receiver" "$(err_code "$DIR/memory/err_capsule_storing_method.xp")" "XP3009"
check_eq "--allocation-report shows inferred region signatures" "$("$XPHAGE" --allocation-report "$DIR/memory/region_poly.xp" 2>/dev/null | grep -c "forall r")" "5"
check_eq "--allocation-report names capsule region and depth" "$("$XPHAGE" --allocation-report "$DIR/memory/region_poly.xp" 2>/dev/null | grep -c "region=capsule:first@1")" "2"
check_eq "--allocation-report shows helper-loop auto-capsule placement" "$("$XPHAGE" --allocation-report "$DIR/memory/region_poly.xp" 2>/dev/null | grep -c "auto-capsule:")" "1"
check_eq "mutually recursive region signatures converge in capsule" "$(run "$DIR/memory/region_mutual.xp")" "1
1"
check_eq "--allocation-report mutually recursive result is caller region, not unknown" "$("$XPHAGE" --allocation-report "$DIR/memory/region_mutual.xp" 2>/dev/null | grep -c "Vec<str>@caller")" "2"
check_eq "--allocation-report per-site region variables" "$("$XPHAGE" --allocation-report "$DIR/memory/region_poly.xp" 2>/dev/null | grep -c "site=a")" "6"
check_eq "loan liveness: dead loan does not block mutation (branch-sensitive)" "$(run "$DIR/memory/loan_liveness.xp")" "1
2
2"
check_eq "XP3020 origin mutated while loan live" "$(err_code "$DIR/memory/err_loan_invalidated.xp")" "XP3020"
check_eq "XP3020 lost write through local mut_ref loan" "$(err_code "$DIR/memory/err_loan_lost_write.xp")" "XP3020"
check_eq "XP3020 conditional-origin loan invalidated" "$(err_code "$DIR/memory/err_loan_conditional_origin.xp")" "XP3020"
check_eq "XP3020 shadowed inner loan invalidated (distinct loan identity)" "$(err_code "$DIR/memory/err_loan_shadowed.xp")" "XP3020"
check_eq "shadowed loans dead at mutation stay legal" "$(run "$DIR/memory/loan_shadowed.xp")" "1
1
4"
check_eq "XP3020 reborrow chain invalidated via subset edge" "$(err_code "$DIR/memory/err_loan_reborrow_chain.xp")" "XP3020"
check_eq "XP3020 conditional origin through two calls" "$(err_code "$DIR/memory/err_loan_conditional_two_calls.xp")" "XP3020"
check_eq "XP3020 mutation before loan use in same statement (per-point)" "$(err_code "$DIR/memory/err_loan_same_statement.xp")" "XP3020"
check_eq "loan use before mutation in same statement stays legal" "$(run "$DIR/memory/loan_same_statement_ok.xp")" "3"
check_eq "XP3020 loan invalidated by mutation point inside lambda body" "$(err_code "$DIR/memory/err_loan_lambda_body.xp")" "XP3020"
check_eq "XP3020 lost write through mut_ref loan inside lambda body" "$(err_code "$DIR/memory/err_loan_lambda_lost_write.xp")" "XP3020"
check_eq "per-point subset: mut_ref loan reassignment splits origin" "$(run "$DIR/memory/loan_reassign_ok.xp")" "1
1
2"
check_eq "XP3020 fresh loan judged against new origin after reassignment" "$(err_code "$DIR/memory/err_loan_reassign_new_origin.xp")" "XP3020"
check_eq "XP3020 branch reassignment does not split loan at join" "$(err_code "$DIR/memory/err_loan_reassign_branch.xp")" "XP3020"
check_eq "XP3020 branch-join union: new origin judged at join" "$(err_code "$DIR/memory/err_loan_branch_join_union.xp")" "XP3020"
check_eq "all-branch reassign kills old origin at join" "$(run "$DIR/memory/loan_all_branch_reassign_ok.xp")" "1
2
1
3"
check_eq "XP3020 all-branch reassign: branch new origin judged at join" "$(err_code "$DIR/memory/err_loan_all_branch_new_origin.xp")" "XP3020"
check_eq "loop-join kill: guaranteed loop reassign kills old origin" "$(run "$DIR/memory/loan_loop_join_kill_ok.xp")" "1
2"
check_eq "XP3020 loop-join kill: body new origin judged at join" "$(err_code "$DIR/memory/err_loan_loop_join_new_origin.xp")" "XP3020"
check_eq "XP3020 maybe-zero loop keeps union of origins" "$(err_code "$DIR/memory/err_loan_loop_maybe_zero.xp")" "XP3020"
check_eq "const-bound range guaranteed-loop join kills old origin" "$(run "$DIR/memory/loan_const_range_join_ok.xp")" "3
3
3"
check_eq "XP3020 empty const-bound range keeps union of origins" "$(err_code "$DIR/memory/err_loan_const_range_empty.xp")" "XP3020"
check_eq "XP3020 mutable shadow of const bound keeps union of origins" "$(err_code "$DIR/memory/err_loan_const_range_shadowed.xp")" "XP3020"
check_eq "XP3020 const-bound loop join loan judged against body new origin" "$(err_code "$DIR/memory/err_loan_const_range_new_origin.xp")" "XP3020"
check_eq "const-bound while / derived-bound branch join kills old origin" "$(run "$DIR/memory/loan_const_while_join_ok.xp")" "3
3
3
3
3"
check_eq "XP3020 counter mutated before const-bound while keeps union" "$(err_code "$DIR/memory/err_loan_const_while_unproven.xp")" "XP3020"
check_eq "XP3020 const-bound while join loan judged against body new origin" "$(err_code "$DIR/memory/err_loan_const_while_new_origin.xp")" "XP3020"
check_eq "XP3020 break before reassign keeps union of origins" "$(err_code "$DIR/memory/err_loan_loop_break.xp")" "XP3020"
check_eq "loop-join kill: while true break after reassign kills old origin" "$(run "$DIR/memory/loan_while_true_break_ok.xp")" "1
2"
check_eq "loop-join kill: break after reassign in guaranteed for kills old origin" "$(run "$DIR/memory/loan_break_after_reassign_ok.xp")" "1
2"
check_eq "XP3020 while true break before reassign keeps union of origins" "$(err_code "$DIR/memory/err_loan_while_true_break_before.xp")" "XP3020"
check_eq "XP3020 while-true join loan judged against body new origin" "$(err_code "$DIR/memory/err_loan_while_true_new_origin.xp")" "XP3020"
check_eq "probe-arm join kill: every arm reassigns kills old origin" "$(run "$DIR/memory/loan_probe_arm_join_ok.xp")" "1
2
1
3"
check_eq "XP3020 probe-arm join loan judged against arm new origin" "$(err_code "$DIR/memory/err_loan_probe_arm_new_origin.xp")" "XP3020"
check_eq "XP3020 probe without wildcard keeps union of origins" "$(err_code "$DIR/memory/err_loan_probe_no_wildcard.xp")" "XP3020"
check_eq "returning-branch join exclusion kills old origin" "$(run "$DIR/memory/loan_returning_branch_ok.xp")" "3
3
1
2"
check_eq "region inference: closure field reassignment installs summary" "$(run "$DIR/memory/region_closure_field_reassign.xp")" "1
2
3
11
10"
check_eq "XP3009 storing closure reassigned into field" "$(err_code "$DIR/memory/err_capsule_closure_field_reassign_storing.xp")" "XP3009"
check_eq "XP3009 branch closure field reassignment installs no summary" "$(err_code "$DIR/memory/err_capsule_closure_field_reassign_branch.xp")" "XP3009"
check_eq "XP3020 returning-branch join loan judged against reaching new origin" "$(err_code "$DIR/memory/err_loan_returning_new_origin.xp")" "XP3020"
check_eq "XP3020 break before return keeps union of origins" "$(err_code "$DIR/memory/err_loan_break_before_return.xp")" "XP3020"
check_eq "guaranteed-loop branch contribution kills old origin" "$(run "$DIR/memory/loan_guaranteed_loop_branch_ok.xp")" "3
3
3"
check_eq "XP3020 guaranteed-loop branch loan judged against loop new origin" "$(err_code "$DIR/memory/err_loan_guaranteed_loop_branch_new_origin.xp")" "XP3020"
check_eq "XP3020 break before loop reassign keeps union of origins" "$(err_code "$DIR/memory/err_loan_loop_branch_break_before.xp")" "XP3020"
check_eq "nested-join contribution kills old origin" "$(run "$DIR/memory/loan_nested_join_ok.xp")" "3
3
3
3"
check_eq "XP3020 break in probe arm before reassign keeps union" "$(err_code "$DIR/memory/err_loan_probe_loop_break_before.xp")" "XP3020"
check_eq "XP3020 nested probe join loan judged against arm new origin" "$(err_code "$DIR/memory/err_loan_probe_loop_new_origin.xp")" "XP3020"
check_eq "capsule-block nested join kills old origin" "$(run "$DIR/memory/loan_capsule_join_ok.xp")" "3
3
3
3"
check_eq "XP3020 capsule join loan judged against new origin" "$(err_code "$DIR/memory/err_loan_capsule_join_new_origin.xp")" "XP3020"
check_eq "XP3020 break inside capsule before reassign keeps union" "$(err_code "$DIR/memory/err_loan_capsule_break_before.xp")" "XP3020"
check_eq "nested guaranteed-loop join kills old origin" "$(run "$DIR/memory/loan_nested_loop_join_ok.xp")" "3
3
3
3"
check_eq "XP3020 nested-loop join loan judged against new origin" "$(err_code "$DIR/memory/err_loan_nested_loop_new_origin.xp")" "XP3020"
check_eq "XP3020 break in inner loop before reassign keeps union" "$(err_code "$DIR/memory/err_loan_nested_loop_break_before.xp")" "XP3020"
check_eq "exhaustive probe join kills old origin" "$(run "$DIR/memory/loan_exhaustive_probe_join_ok.xp")" "3
3
3
3"
check_eq "XP3020 exhaustive-probe join loan judged against new origin" "$(err_code "$DIR/memory/err_loan_exhaustive_probe_new_origin.xp")" "XP3020"
check_eq "XP3020 probe missing a variant keeps union" "$(err_code "$DIR/memory/err_loan_probe_missing_variant.xp")" "XP3020"
check_eq "capsule outer store/mutation allocates in owner region" "$(run "$DIR/memory/capsule_outer_store.xp")" "101
101
49
hello
world
xy"
check_eq "branch-join union: unrelated mutation stays legal" "$(run "$DIR/memory/loan_branch_join_ok.xp")" "1
2"
check_eq "lambda snapshot capture does not invalidate outer loan" "$(run "$DIR/memory/loan_lambda_ok.xp")" "3
1
1"
check_eq "--explain XP3020 prints the loan explanation" "$("$XPHAGE" --explain XP3020 2>/dev/null | head -1)" "error[XP3020]: loan invalidated while still live"
check_eq "XP3021 local loan assigned into parameter placeholder" "$(err_code "$DIR/memory/err_loan_placeholder_assign.xp")" "XP3021"
check_eq "XP3021 local loan stored into parameter field placeholder" "$(err_code "$DIR/memory/err_loan_placeholder_store.xp")" "XP3021"
check_eq "XP3021 local loan escapes through storing callee" "$(err_code "$DIR/memory/err_loan_placeholder_escape.xp")" "XP3021"
check_eq "placeholder-to-placeholder flow stays legal" "$(run "$DIR/memory/loan_placeholder_ok.xp")" "2"
check_eq "--explain XP3021 prints the illegal-subset explanation" "$("$XPHAGE" --explain XP3021 2>/dev/null | head -1)" "error[XP3021]: local loan flows into a placeholder origin"

section "Lysogen Phase 3: generational handles (world slot table)"
check_eq "world add/get/update/remove, slot reuse bumps generation, stale stays stale" "$(run "$DIR/memory/world_handle_basic.xp")" "2
100
true
90
50
false
true
true
true
true
enemy2
2"
check_eq "world graph cycle via handles, removal stales edges, clear stales all" "$(run "$DIR/memory/world_handle_graph.xp")" "2
b
c
false
true
2
0
false
d
false"
check_eq "foreign and null handles rejected through Option/false, never resolved" "$(run "$DIR/memory/world_handle_foreign.xp")" "10
-1
-1
false
false
10
true
1
true
false
true
true
false
false
true
true"
check_eq "world_require on stale handle: stdout stops at the panic" "$(run_stdout "$DIR/memory/world_require_stale.xp")" "before"
check_eq "world_require on stale handle: panic names the handle" "$(run_stderr "$DIR/memory/world_require_stale.xp")" "panic: world_require: stale handle (index 0, generation 1) -- the value was removed or never existed in this world"
check_eq "world_require on foreign handle: panic names both tags" "$(run_stderr "$DIR/memory/world_require_foreign.xp")" "panic: world_require: handle belongs to a different world (handle tag 1, world tag 2)"
check_eq "Handle<Player> passed to World<Enemy> is XP2013" "$(err_code "$DIR/memory/err_world_handle_type.xp")" "XP2013"
check_eq "len() countdown terminates, len() - n goes negative (signed int)" "$(run "$DIR/memory/len_countdown.xp")" "30
20
10
-2
-2"



section "Declarative .xui lowering + flux observer (compiler-native, stub engine)"
XUI_EXP="root=0 count=0 wifi=1
count=1 wifi=2
after events:
  [0] orbit
  [1] orbit_h
  [2] Fusion Home
  [3] spacer_w
  [4] WiFi 2
  [5] orbit
  [6] signal
  [7] orbit
  [8] Settings
  [9] spacer
  [10] Your name
  [11] Wi-Fi
  [12] divider
  [13] slider
  [14] orbit_h
  [15] image7
  [16] spacer
  [17] Count: 1
  [18] orbit
  [19] orbit_h
  [20] signal
  [21] Users: 1,234
  [22] signal
  [23] Rating: 4.9
  [24] orbit_h
  [25] -
  [26] spacer_w
  [27] +
  log set_text Count: 1
  log set_text Count: 2
  log set_text Count: 1
  log set_text WiFi 2"
# The set_text log is the observer proof: count mutations re-render
# only the Count Vision, wifi only the WiFi Vision, and the title
# Vision (depends on title alone) is never re-rendered. There is
# no update pulse in the lowered program to call.
check_eq ".xui screen + stub engine + driver (flux observer, dependency-selective)" "$(run "$DIR/xui/screen.xui" "$DIR/xui/engine_stub.xp" "$DIR/xui/driver.xp0")" "$XUI_EXP"

XUI_PRO_EXP="root=0 save=3 home=1 profile=2
  [0] orbit
  [1] beambar:Fusion
  [2] Save
  [3] orbit
  [4] signal
  [5] orbit_h
  [6] halo:NH
  [7] Nahid
  [8] beacon:3
  [9] probe:Search...
  [10] tag:Bangla
  [11] tick:Wi-Fi
  [12] choice:Dark
  [13] pulsebar:65
  [14] orbit
  [15] Count: 0
  [16] Hidden
  [17] orbit
  [18] Row
  [19] Row
  [20] stream:52
  [21] row:Alpha
  [22] row:Beta
  [23] veil:0
  [24] Delete?
  [25] Sure?
  [26] Delete
  [27] navorbit:1
  [28] tab:Home
  [29] tab:Profile
  log show 23"
check_eq ".xui professional vocabulary (forge/probe/repeat/BeamBar/NavOrbit/Stream/Veil)" "$(run "$DIR/xui/pro.xui" "$DIR/xui/engine_stub.xp" "$DIR/xui/pro_driver.xp0")" "$XUI_PRO_EXP"
check_eq "XP2100 unknown .xui component" "$(err_code "$DIR/xui/err_unknown.xui" "$DIR/xui/engine_stub.xp")" "XP2100"
check_eq "XP2100 strand not lowered yet" "$(err_code "$DIR/xui/err_strand.xui" "$DIR/xui/engine_stub.xp")" "XP2100"
check_eq "XP2100 Toggle flux binding not lowered yet" "$(err_code "$DIR/xui/err_flux_binding.xui" "$DIR/xui/engine_stub.xp")" "XP2100"
check_eq "negative literal globals (shadow/atom/flux) agree" "$(run "$DIR/xui/neg_global.xp")" "-1 -42 -7
5"
section "Stage 1b: branch-aware moved state"
check_eq "move in if-branch, use in else-branch is fine" "$(run "$DIR/stage10/branch_move_else_ok.xp")" "1
9"
check_eq "move in both branches, use after is XP3001" "$(err_code "$DIR/stage10/err_branch_move_use_after.xp")" "XP3001"
check_eq "move + reassign in branch, use after is fine" "$(run "$DIR/stage10/branch_move_reassign_ok.xp")" "1
1"

check_eq "explicit stdlib files + ~link merge once" "$(run "$DIR/../../library/os/os.xh" "$DIR/../../library/net/net.xh" "$DIR/stage10/explicit_stdlib_link.xp")" "true
OK"
check_eq "XP2100 .xui without Fusion engine modules" "$(err_code "$DIR/xui/screen.xui")" "XP2100"

section "Lysogen Phase 4: tri-modular trust zone (XP3010-XP3014)"
zone_codes() { run "$@" | sed 's/\x1b\[[0-9;]*m//g' | grep -o 'XP301[0-9]' | sort -u | tr '\n' ' '; }
check_eq "clean tri-modular zones run, no findings" "$(run "$DIR/zone/clean_logic.xh" "$DIR/zone/clean_ui.xui" "$DIR/zone/clean_main.xp0")" "48"
check_eq "clean zones pass --zone=strict" "$("$XPHAGE" build --zone=strict "$DIR/zone/clean_logic.xh" "$DIR/zone/clean_ui.xui" "$DIR/zone/clean_main.xp0" -o /tmp/xphage_zone_clean 2>&1 | grep -c XP301)" "0"
check_eq "Logic-zone FFI/unsafe/ambient/mut_ref warn XP3010/XP3011/XP3012/XP3014, still runs" "$(zone_codes "$DIR/zone/logic_bad.xh" "$DIR/zone/engine_main.xp0")" "XP3010 XP3011 XP3012 XP3014 "
check_eq "Logic top-level execution is XP3013 in unsafe report" "$("$XPHAGE" --unsafe-report "$DIR/zone/logic_placement.xh" 2>/dev/null | grep -c 'placement findings 1')" "1"
check_eq "UI-zone mut_ref param warns XP3014" "$(zone_codes "$DIR/zone/ui_bad.xui" "$DIR/zone/ui_main.xp0")" "XP3014 "
check_eq "UI top-level execution is XP3013 in unsafe report" "$("$XPHAGE" --unsafe-report "$DIR/zone/ui_placement.xui" 2>/dev/null | grep -c 'placement findings 1')" "1"
check_eq "--zone=strict promotes Logic findings to errors" "$("$XPHAGE" build --zone=strict "$DIR/zone/logic_bad.xh" "$DIR/zone/engine_main.xp0" -o /tmp/xphage_zone_strict 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | grep -c 'error\[XP301')" "6"
check_eq "--zone=off silences findings, program runs" "$(run --zone=off "$DIR/zone/logic_bad.xh" "$DIR/zone/engine_main.xp0" | grep -v '^top-level' | tail -1)" "3"
check_eq "Beginner .xp FFI stays silent by default (no project breaks)" "$(run "$DIR/zone/beginner_ffi.xp")" "5"
check_eq "Beginner .xp FFI is an error only under --zone=strict" "$("$XPHAGE" build --zone=strict "$DIR/zone/beginner_ffi.xp" -o /tmp/xphage_zone_beginner 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | grep -o 'error\[XP3010\]' | head -1)" "error[XP3010]"
check_eq "--unsafe-report counts Engine surface, restricted zones clean" "$("$XPHAGE" --unsafe-report "$DIR/zone/clean_logic.xh" "$DIR/zone/clean_ui.xui" "$DIR/zone/clean_main.xp0" 2>/dev/null | grep -c 'restricted Logic/UI zones, excluding stdlib: 0')" "1"
check_eq "--explain XP3014 teaches zone crossing" "$("$XPHAGE" --explain XP3014 | head -1)" "error[XP3014]: mutable alias crosses a trust zone"

section "Lysogen Phase 5: layout + proof-based check elimination"
check_eq "small-vector inline storage: growth past 8, clone independence, clear/refill, forge elements" "$(run "$DIR/memory/layout_small_vec.xp")" "20
0
49
64
361
0
999
361
19
0
42
12
33
3
777
p"
check_eq "guarded/counted-loop indexing identical whether bounds check eliminated or kept; Map get never rewritten" "$(run "$DIR/memory/layout_bce.xp")" "5050
2
200
-2
-1
33
0
1
140"
check_eq "guard does not prove index after shrink through a call: panic contract kept" "$(run_stderr "$DIR/memory/layout_bce_panic.xp")" "panic: Vec.get: index out of range"
check_eq "move elision preserves value-copy semantics (fresh moves, named copies)" "$(run "$DIR/memory/layout_move_copy.xp")" "21
63
21
21
99
3
4
1
55"
check_eq "--layout-report shows forge layout and check elimination" "$("$XPHAGE" --layout-report "$DIR/memory/layout_bce.xp" 2>/dev/null | grep -c 'proof-based check elimination')" "1"
check_eq "BCE counted-loop propagation + summary survival across pure call" "$(run "$DIR/memory/bce_deepening.xp")" "4950
14850"
check_eq "--layout-report: both deepening checks proven redundant" "$("$XPHAGE" --layout-report "$DIR/memory/bce_deepening.xp" 2>/dev/null | grep -c '2 of 2 Vec index bounds checks')" "1"

section "Lysogen Phase 6: Echo structured concurrency + FFI safety"
check_eq "echo scope nursery: spawn/join in order, cancel_join deterministic cleanup" "$(run "$DIR/task/echo_scope.xp")" "2
21
-15"
check_eq "ffi callback guard: alive call, revoke, late call returns -1" "$(run "$DIR/task/ffi_callback_guard.xp")" "42
true
true
-1
false
7"
check_eq "echo snapshot capture + immutable const share is legal" "$(run "$DIR/task/echo_snapshot_ok.xp")" "42"
check_eq "XP3015 child touches mutable global/flux" "$(err_code "$DIR/memory/err_echo_global_race.xp")" "XP3015"
check_eq "XP3016 child captures mut_ref alias" "$(err_code "$DIR/memory/err_echo_ref_capture.xp")" "XP3016"
check_eq "XP3016 child captures non-Send forge (raw pointer field)" "$(err_code "$DIR/memory/err_echo_not_send.xp")" "XP3016"
check_eq "XP3017 malformed FFI contract" "$(err_code "$DIR/memory/err_ffi_contract.xp")" "XP3017"
check_eq "--unsafe-report shows FFI contract surface" "$("$XPHAGE" --unsafe-report "$DIR/memory/err_ffi_contract.xp" 2>/dev/null | grep -c 'ffi contracts 1')" "1"
check_eq "--explain XP3016" "$("$XPHAGE" --explain XP3016 2>/dev/null | grep -c 'mutable alias')" "1"
check_eq "send/sync ok: snapshot aggregate, read-only shared closure, generic Wrap, task_map, thread(safe) FFI" "$(run "$DIR/task/send_sync_ok.xp")" "57
84"
check_eq "XP3019 shared closure mutates captured Vec (not Sync)" "$(err_code "$DIR/memory/err_echo_not_sync_closure.xp")" "XP3019"
check_eq "XP3019 forge closure field captured into child (not Sync)" "$(err_code "$DIR/memory/err_echo_not_sync_field.xp")" "XP3019"
check_eq "XP3019 task_map_int work mutates capture (concurrent, not Sync)" "$(err_code "$DIR/memory/err_task_map_not_sync.xp")" "XP3019"
check_eq "XP3016 inferred raw-pointer binding captured" "$(err_code "$DIR/memory/err_echo_inferred_ptr.xp")" "XP3016"
check_eq "XP3016 returned non-Send forge captured" "$(err_code "$DIR/memory/err_echo_returned_not_send.xp")" "XP3016"
check_eq "XP3016 self capture of non-Send forge in method spawn" "$(err_code "$DIR/memory/err_echo_self_not_send.xp")" "XP3016"
check_eq "XP3016 nested spawn captures task-local raw pointer" "$(err_code "$DIR/memory/err_echo_nested_ptr.xp")" "XP3016"
check_eq "XP3016 reassigned closure judged by latest literal" "$(err_code "$DIR/memory/err_echo_reassigned_closure.xp")" "XP3016"
check_eq "XP3016 generic pulse instantiated with non-Send spawn capture" "$(err_code "$DIR/memory/err_echo_generic_not_send.xp")" "XP3016"
check_eq "XP3016 concurrent HTTP handler captures mut_ref" "$(err_code "$DIR/memory/err_http_handler_capture.xp")" "XP3016"
check_eq "XP3015 method called from child touches flux" "$(err_code "$DIR/memory/err_echo_method_flux.xp")" "XP3015"
check_eq "XP3017 thread(main) FFI called from child via helper" "$(err_code "$DIR/memory/err_ffi_thread_main_child.xp")" "XP3017"
check_eq "XP3017 thread(unsafe) FFI called from child" "$(err_code "$DIR/memory/err_ffi_thread_unsafe_child.xp")" "XP3017"
check_eq "--explain XP3019" "$("$XPHAGE" --explain XP3019 2>/dev/null | grep -c 'different questions')" "1"

section "Lysogen Phase 7: formal core parity finds + PGO"
check_eq "Vec.reserve: capacity hint, no-op cases, contents intact" "$(run "$DIR/memory/vec_reserve.xp")" "0
500
499
hello
1"
check_eq "probe wildcard not last: first-match, arms after _ unreachable" "$(run "$DIR/control/probe_wildcard_order.xp")" "99
7"
# PGO: train, then guided rebuild must print the same result,
# and the allocation/cache report must name the presize.
PGO_TMP="$(mktemp -d)"
"$XPHAGE" build $BACKEND_FLAG --pgo-generate="$PGO_TMP/prof.xprof" -o "$PGO_TMP/train" "$DIR/memory/pgo_train.xp" >/dev/null 2>&1
PGO_TRAIN_OUT="$("$PGO_TMP/train" 2>/dev/null)"
"$XPHAGE" build $BACKEND_FLAG --pgo-use="$PGO_TMP/prof.xprof" -o "$PGO_TMP/guided" "$DIR/memory/pgo_train.xp" >/dev/null 2>&1
PGO_GUIDED_OUT="$("$PGO_TMP/guided" 2>/dev/null)"
check_eq "PGO train/guided output parity" "$PGO_TRAIN_OUT/$PGO_GUIDED_OUT" "5300/5300"
check_eq "PGO allocation/cache report names Vec presize" "$("$XPHAGE" --pgo-use="$PGO_TMP/prof.xprof" --layout-report "$DIR/memory/pgo_train.xp" 2>/dev/null | grep -c 'reserve(500)')" "1"
# Regression: arm reorder must not resurrect arms after a
# wildcard (first-match semantics). Found live-verifying the
# v0.3.0 release archive; guided output changed 149 -> 80.
"$XPHAGE" build $BACKEND_FLAG --pgo-generate="$PGO_TMP/wild.xprof" -o "$PGO_TMP/wild_train" "$DIR/control/probe_wildcard_order.xp" >/dev/null 2>&1
PGO_WILD_TRAIN="$("$PGO_TMP/wild_train" 2>/dev/null | tr '\n' ' ')"
"$XPHAGE" build $BACKEND_FLAG --pgo-use="$PGO_TMP/wild.xprof" -o "$PGO_TMP/wild_guided" "$DIR/control/probe_wildcard_order.xp" >/dev/null 2>&1
PGO_WILD_GUIDED="$("$PGO_TMP/wild_guided" 2>/dev/null | tr '\n' ' ')"
check_eq "PGO arm reorder keeps arms after wildcard unreachable" "$PGO_WILD_TRAIN/$PGO_WILD_GUIDED" "99 7 /99 7 "
rm -rf "$PGO_TMP"

echo "══════════════════════════════════════════════"
printf "  ${G}PASS${X}: %-3d   ${R}FAIL${X}: %-3d   Total: %d\n" "$PASS" "$FAIL" "$((PASS+FAIL))"

echo "══════════════════════════════════════════════"
if [ "$FAIL" -eq 0 ]; then
    echo -e "  ${G}ALL GOLDEN TESTS PASSED ✓${X}"
    echo -e "  Compiler handles all combinations identically."
    exit 0
else
    echo -e "  ${R}FAILURES: $FAIL ✗${X}"
    exit 1
fi
