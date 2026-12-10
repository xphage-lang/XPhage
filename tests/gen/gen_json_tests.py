# Regenerates tests/golden/stdlib/json_{docs,access,errors}.{xp,expected}.
#   python3 tests/gen/gen_json_tests.py
# The .expected files are NOT produced by the compiler under test: Python's
# json module is the oracle. Every number in a document is modelled as an
# XPhage float (json.loads with parse_int=parse_float=float), and the
# canonical text is Python's structure re-serialized under the json module's
# documented number rule (library/json/json.xh header):
#   * non-finite -> null
#   * integral and within int range -> the integer text
#   * otherwise -> format(x, '.6g'), which reproduces the C++ %g-style text
#     that `beam`, f-strings and string's float_to_str all print (verified
#     against all three backends; e.g. 1e20 -> '1e+20', 1e-7 -> '1e-07',
#     0.12345678901234567 -> '0.123457').
# Object keys are emitted sorted (byte-wise == code-point order for UTF-8),
# matching the module's deterministic serializer. Error expectations are
# hand-computed from the documented error contract (position = byte offset
# of the offending byte); the messages are the module's documented strings.
import os, json

OUT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'golden', 'stdlib'))
os.makedirs(OUT, exist_ok=True)

INT64_MIN = -9223372036854775808.0
INT64_MAX_EXCL = 9223372036854775808.0

def xp_num(f):
    if f != f or f in (float('inf'), float('-inf')):
        return 'null'
    if INT64_MIN <= f < INT64_MAX_EXCL and float(int(f)) == f:
        return str(int(f))
    return format(f, '.6g')

def xp_quote(s):
    return json.dumps(s, ensure_ascii=False)

def xp_dumps(v):
    if v is None: return 'null'
    if v is True: return 'true'
    if v is False: return 'false'
    if isinstance(v, float): return xp_num(v)
    if isinstance(v, str): return xp_quote(v)
    if isinstance(v, list): return '[' + ','.join(xp_dumps(e) for e in v) + ']'
    if isinstance(v, dict):
        return '{' + ','.join(xp_quote(k) + ':' + xp_dumps(v[k]) for k in sorted(v.keys())) + '}'
    raise TypeError(v)

def xp_pretty(v, d=0):
    if isinstance(v, list):
        if not v: return '[]'
        inner = ',\n'.join('  ' * (d + 1) + xp_pretty(e, d + 1) for e in v)
        return '[\n' + inner + '\n' + '  ' * d + ']'
    if isinstance(v, dict):
        if not v: return '{}'
        inner = ',\n'.join('  ' * (d + 1) + xp_quote(k) + ': ' + xp_pretty(v[k], d + 1) for k in sorted(v.keys()))
        return '{\n' + inner + '\n' + '  ' * d + '}'
    return xp_dumps(v)

def load(text):
    return json.loads(text, parse_int=float, parse_float=float)

def xp_lit(s):
    out = '"'
    for ch in s:
        o = ord(ch)
        if ch == '"': out += '\\"'
        elif ch == '\\': out += '\\\\'
        elif ch == '\n': out += '\\n'
        elif ch == '\r': out += '\\r'
        elif ch == '\t': out += '\\t'
        elif o < 32 or o == 127: out += '\\u{%x}' % o
        else: out += ch
    return out + '"'

# ---------------------------------------------------------------- docs suite
DOCS = [
    ('null', 'null'),
    ('true', 'true'),
    ('false', 'false'),
    ('zero', '0'),
    ('negzero', '-0'),
    ('int', '42'),
    ('negint', '-17'),
    ('pi-ish', '3.14159'),
    ('exp100', '1e2'),
    ('exp100b', '1E+2'),
    ('small-exp', '2.5e-3'),
    ('big-exp', '1e20'),
    ('tiny-exp', '1e-7'),
    ('beyond-int64', '12345678901234567890'),
    ('long-digits', '0.12345678901234567'),
    ('fixed-boundary', '0.000123456'),
    ('sci-boundary', '1234567.5'),
    ('empty-str', '""'),
    ('hello', '"hello"'),
    ('escapes', '"a\\nb\\t\\"q\\"\\\\\\/\\b\\f\\r"'),
    ('raw-unicode', '"caf\u00e9 \U0001F389"'),
    ('esc-unicode', '"caf\\u00e9"'),
    ('surrogate-pair', '"\\uD83C\\uDF89"'),
    ('ctrl-escapes', '"\\u0001\\u001f"'),
    ('empty-arr', '[]'),
    ('empty-obj', '{}'),
    ('arr-ints', '[1,2,3]'),
    ('arr-nested', '[[1,[2,[3]]]]'),
    ('arr-mixed', '[1,"two",true,false,null,[],{}]'),
    ('arr-ws', '  [ 1 ,\n 2 ]  '),
    ('obj-one', '{"a":1}'),
    ('obj-sorted', '{"b":2,"a":1}'),
    ('obj-dup', '{"a":1,"a":2}'),
    ('obj-nested', '{"x":{"y":{"z":[true]}}}'),
    ('obj-empty-key', '{"":1}'),
    ('obj-unicode-key', '{"\u00e9":1}'),
    ('deep40', '[' * 40 + '1' + ']' * 40),
    ('record', '{"name":"Ada","tags":["x","y"],"score":9.5,"active":true,"meta":null}'),
]

docs_lines = ['~link "json"', '', '''pulse show_doc(label: str, text: str) {
    atom r = json_parse(text)
    probe r {
        diverge Result.Ok(v) -> {
            atom s = json_stringify(v)
            beam f"{label} {s}"
            atom r2 = json_parse(s)
            probe r2 {
                diverge Result.Ok(v2) -> {
                    atom r3 = json_parse(json_stringify(v2))
                    probe r3 {
                        diverge Result.Ok(v3) -> { beam f"{label} rt {json_equal(v2, v3)}" }
                        diverge Result.Err(e) -> { beam f"{label} rt parseerr" }
                    }
                }
                diverge Result.Err(e) -> { beam f"{label} rt parseerr" }
            }
        }
        diverge Result.Err(e) -> { beam f"{label} err @{e.position} {e.message}" }
    }
}

pulse main() {''']
docs_exp = []
for label, text in DOCS:
    docs_lines.append(f'    show_doc("{label}", {xp_lit(text)})')
    canon = xp_dumps(load(text))
    docs_exp.append(f'{label} {canon}')
    docs_exp.append(f'{label} rt true')
docs_lines.append('}')
open(f'{OUT}/json_docs.xp', 'w', encoding='utf-8').write('\n'.join(docs_lines) + '\n')
open(f'{OUT}/json_docs.expected', 'w', encoding='utf-8').write('\n'.join(docs_exp) + '\n')
print('json_docs', len(DOCS), 'docs')

# ---------------------------------------------------------------- errors suite
# (label, text-as-XPhage-expression, expected position, expected message)
ERRORS = [
    ('empty', '""', 0, 'unexpected end of input'),
    ('ws-only', '"   "', 3, 'unexpected end of input'),
    ('trailing-comma-arr', '"[1, 2,]"', 6, 'unexpected character'),
    ('trailing-comma-obj', '"{\\"a\\":1,}"', 7, 'expected string key in object'),
    ('single-quotes', '"{\'a\':1}"', 1, 'expected string key in object'),
    ('unterminated-str', '"\\"abc"', 4, 'unterminated string'),
    ('bad-escape', '"\\"a\\\\q\\""', 3, 'invalid escape character'),
    ('bad-hex', '"\\"a\\\\u12G4\\""', 6, 'invalid hex digit in \\u escape'),
    ('short-hex', '"\\"a\\\\u12\\""', 4, 'incomplete \\u escape'),
    ('lone-high', '"\\"a\\\\uD800\\""', 8, 'lone high surrogate in string'),
    ('lone-low', '"\\"a\\\\uDC00\\""', 8, 'lone low surrogate in string'),
    ('high-then-nonlow', '"\\"a\\\\uD800\\\\u0041\\""', 14, 'high surrogate not followed by a low surrogate'),
    ('arr-missing-comma', '"[1 2]"', 3, "expected ',' or ']' in array"),
    ('obj-missing-colon', '"{\\"a\\" 1}"', 5, "expected ':' after object key"),
    ('leading-zero', '"01"', 1, 'trailing characters after JSON value'),
    ('trailing-dot', '"1."', 0, 'invalid number: digit expected after decimal point'),
    ('empty-exponent', '"1e"', 0, 'invalid number: digit expected in exponent'),
    ('lone-minus', '"-"', 0, 'invalid number'),
    ('plus', '"+1"', 0, 'unexpected character'),
    ('dot-five', '".5"', 0, 'unexpected character'),
    ('nan-lit', '"NaN"', 0, 'unexpected character'),
    ('inf-lit', '"Infinity"', 0, 'unexpected character'),
    ('short-lit', '"tru"', 0, 'invalid literal'),
    ('lit-trailing', '"truex"', 4, 'trailing characters after JSON value'),
    ('unterminated-arr', '"[1,2"', 4, "expected ',' or ']' in array"),
    ('unterminated-obj', '"{\\"a\\":1"', 6, "expected ',' or '}' in object"),
    ('obj-missing-value', '"{\\"a\\":}"', 5, 'unexpected character'),
    ('raw-tab-in-str', '"\\"a\\tb\\""', 2, 'unescaped control character in string'),
    ('overflow-num', '"1e999"', 0, 'number out of range'),
    ('extra-bracket', '"[1,2]]"', 5, 'trailing characters after JSON value'),
]
err_lines = ['~link "json"', '~link "string"', '', '''pulse show_err(label: str, text: str) {
    atom r = json_parse(text)
    probe r {
        diverge Result.Ok(v) -> { beam f"{label} NOERROR {json_stringify(v)}" }
        diverge Result.Err(e) -> { beam f"{label} err @{e.position} {e.message}" }
    }
}

pulse main() {''']
err_exp = []
for label, expr, pos, msg in ERRORS:
    err_lines.append(f'    show_err("{label}", {expr})')
    err_exp.append(f'{label} err @{pos} {msg}')
err_lines.append('    show_err("too-deep", str_repeat("[", 600))')
err_exp.append('too-deep err @512 nesting too deep')
err_lines.append('}')
open(f'{OUT}/json_errors.xp', 'w', encoding='utf-8').write('\n'.join(err_lines) + '\n')
open(f'{OUT}/json_errors.expected', 'w', encoding='utf-8').write('\n'.join(err_exp) + '\n')
print('json_errors', len(ERRORS) + 1, 'cases')

# ---------------------------------------------------------------- access suite
ACCESS_DOC = '{"name":"Ada","age":36,"tags":["x","y"],"addr":{"city":"Paris","zip":"75001"},"active":true,"misc":null}'
acc = load(ACCESS_DOC)
built_model = {'a': [1.0, True, None], 'b': 'x'}

lines = ['~link "json"', '', '''pulse unwrap_json(o: Option<Json>) -> Json {
    probe o {
        diverge Option.Some(v) -> { return v }
        diverge Option.None -> { return Json.Null }
    }
    return Json.Null
}
pulse unwrap_parse(r: Result<Json, JsonError>) -> Json {
    probe r {
        diverge Result.Ok(v) -> { return v }
        diverge Result.Err(e) -> { return Json.Null }
    }
    return Json.Null
}
pulse show_oj(label: str, o: Option<Json>) {
    probe o {
        diverge Option.Some(v) -> { beam f"{label} {json_stringify(v)}" }
        diverge Option.None -> { beam f"{label} none" }
    }
}
pulse show_os(label: str, o: Option<str>) {
    probe o {
        diverge Option.Some(v) -> { beam f"{label} {v}" }
        diverge Option.None -> { beam f"{label} none" }
    }
}
pulse show_of(label: str, o: Option<float>) {
    probe o {
        diverge Option.Some(v) -> { beam f"{label} {v}" }
        diverge Option.None -> { beam f"{label} none" }
    }
}
pulse show_oi(label: str, o: Option<int>) {
    probe o {
        diverge Option.Some(v) -> { beam f"{label} {v}" }
        diverge Option.None -> { beam f"{label} none" }
    }
}
pulse show_ob(label: str, o: Option<bool>) {
    probe o {
        diverge Option.Some(v) -> { beam f"{label} {v}" }
        diverge Option.None -> { beam f"{label} none" }
    }
}

pulse main() {
    atom r = json_parse(DOC)
    probe r {
        diverge Result.Ok(doc) -> {
            beam f"kind {json_kind(doc)}"
            show_oi("len", json_len(doc))
            atom ks = json_keys(doc)
            probe ks {
                diverge Option.Some(kv) -> {
                    shadow joined = ""
                    shadow i = 0
                    while i < kv.len() {
                        if i > 0 { joined = joined + "," }
                        joined = joined + kv.get(i)
                        i += 1
                    }
                    beam f"keys {joined}"
                }
                diverge Option.None -> { beam "keys none" }
            }
            show_oj("get name", json_get(doc, "name"))
            show_os("as_string name", json_as_string(unwrap_json(json_get(doc, "name"))))
            show_of("as_number age", json_as_number(unwrap_json(json_get(doc, "age"))))
            show_oi("len tags", json_len(unwrap_json(json_get(doc, "tags"))))
            show_oj("at tags 0", json_at(unwrap_json(json_get(doc, "tags")), 0))
            show_oj("at tags 5", json_at(unwrap_json(json_get(doc, "tags")), 5))
            show_oj("at tags -1", json_at(unwrap_json(json_get(doc, "tags")), -1))
            show_os("city", json_as_string(unwrap_json(json_get(unwrap_json(json_get(doc, "addr")), "city"))))
            show_oj("get missing", json_get(doc, "nope"))
            atom has_name = json_has(doc, "name")
            atom has_nope = json_has(doc, "nope")
            beam f"has name {has_name}"
            beam f"has nope {has_nope}"
            show_oj("get on arr", json_get(unwrap_json(json_get(doc, "tags")), "x"))
            show_of("as_number name", json_as_number(unwrap_json(json_get(doc, "name"))))
            show_ob("as_bool active", json_as_bool(unwrap_json(json_get(doc, "active"))))
            show_os("as_string age", json_as_string(unwrap_json(json_get(doc, "age"))))
            atom misc_v = unwrap_json(json_get(doc, "misc"))
            beam f"is null misc {json_is_null(misc_v)}"
            atom reord = unwrap_parse(json_parse(REORDERED))
            atom diffv = unwrap_parse(json_parse(DIFF))
            atom arr12 = unwrap_parse(json_parse("[1,2]"))
            atom arr21 = unwrap_parse(json_parse("[2,1]"))
            atom one_i = unwrap_parse(json_parse("1"))
            atom one_f = unwrap_parse(json_parse("1.0"))
            beam f"eq reordered {json_equal(doc, reord)}"
            beam f"eq diff {json_equal(doc, diffv)}"
            beam f"eq arr order {json_equal(arr12, arr21)}"
            beam f"eq 1 vs 1.0 {json_equal(one_i, one_f)}"
        }
        diverge Result.Err(e) -> { beam "doc err" }
    }
    // builders
    shadow arr = json_array_empty()
    arr = unwrap_json(json_push(arr, json_number(1.0)))
    arr = unwrap_json(json_push(arr, json_bool(true)))
    arr = unwrap_json(json_push(arr, json_null()))
    shadow obj = json_object_empty()
    obj = unwrap_json(json_set(obj, "b", json_string("x")))
    obj = unwrap_json(json_set(obj, "a", arr))
    beam f"built {json_stringify(obj)}"
    beam f"built pretty"
    beam json_stringify_pretty(obj)
    show_oj("push non-array", json_push(json_number(1.0), json_null()))
    show_oj("set non-object", json_set(json_string("s"), "k", json_null()))
    atom before = json_array_empty()
    atom after = unwrap_json(json_push(before, json_number(7.0)))
    show_oi("orig len", json_len(before))
    show_oi("new len", json_len(after))
    // number formatting via json_number
''']
exp = []
exp.append('kind object')
exp.append(f"len {len(acc)}")
exp.append('keys ' + ','.join(sorted(acc.keys())))
exp.append(f"get name {xp_dumps(acc['name'])}")
exp.append(f"as_string name {acc['name']}")
exp.append(f"as_number age {xp_num(acc['age'])}")
exp.append(f"len tags {len(acc['tags'])}")
exp.append(f"at tags 0 {xp_dumps(acc['tags'][0])}")
exp.append('at tags 5 none')
exp.append('at tags -1 none')
exp.append(f"city {acc['addr']['city']}")
exp.append('get missing none')
exp.append('has name true')
exp.append('has nope false')
exp.append('get on arr none')
exp.append('as_number name none')
exp.append('as_bool active true')
exp.append('as_string age none')
exp.append('is null misc true')
exp.append('eq reordered true')
exp.append('eq diff false')
exp.append('eq arr order false')
exp.append('eq 1 vs 1.0 true')
exp.append(f"built {xp_dumps(built_model)}")
exp.append('built pretty')
exp.extend(xp_pretty(built_model).split('\n'))
exp.append('push non-array none')
exp.append('set non-object none')
exp.append('orig len 0')
exp.append('new len 1')

NUMFMT = [
    ('1.0', '1.0'), ('1e20', '1e20'), ('1e-7', '1e-7'), ('-0.0', '-0.0'),
    ('0.12345678901234567', '0.12345678901234567'), ('1234567890123456.0', '1234567890123456.0'),
    ('9007199254740991.0', '9007199254740991.0'), ('3.14159265358979', '3.14159265358979'),
    ('2.5', '2.5'), ('100.0', '100.0'), ('0.0001', '0.0001'), ('0.00001', '0.00001'),
    ('-42.5', '-42.5'), ('1.5e300', '1.5e300'),
]
for lit, _ in NUMFMT:
    lines.append(f'    beam f"num {lit} {{json_stringify(json_number({lit}))}}"')
    exp.append(f'num {lit} {xp_num(float(lit))}')
lines.append('    beam f"num inf {json_stringify(json_number(1e308 * 10.0))}"')
exp.append('num inf null')
lines.append('    beam f"num nan {json_stringify(json_number(0.0 / 0.0))}"')
exp.append('num nan null')
lines.append('    beam f"pretty empty {json_stringify_pretty(json_array_empty())} {json_stringify_pretty(json_object_empty())}"')
exp.append('pretty empty [] {}')
lines.append('}')
src = '\n'.join(lines) + '\n'
reordered = '{"misc":null,"active":true,"addr":{"zip":"75001","city":"Paris"},"tags":["x","y"],"age":36,"name":"Ada"}'
diff = ACCESS_DOC.replace('"age":36', '"age":37')
src = src.replace('DOC', xp_lit(ACCESS_DOC)).replace('REORDERED', xp_lit(reordered)).replace('DIFF', xp_lit(diff))
open(f'{OUT}/json_access.xp', 'w', encoding='utf-8').write(src)
open(f'{OUT}/json_access.expected', 'w', encoding='utf-8').write('\n'.join(exp) + '\n')
print('json_access', len(exp), 'expected lines')
