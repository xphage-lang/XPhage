#include "diagnostic.hpp"
#include <algorithm>
#include <fstream>
#include <sstream>

namespace xphage::diag {

namespace {

// Builds the `^^^^` underline beneath a source line, positioned at
// the diagnostic's column and sized to the printed line-number
// gutter width. Must match the "N | " prefix exactly: gutter_width
// spaces, then " | " (note: matching "N | " means gutter_width
// spaces + " | ", i.e. one space, pipe, one space — three chars,
// not two), then `col` more spaces, then the marker(s).  The
// primary span is marked with `^`, a secondary span with `-`,
// so the two stay apart in plain text (the rustc convention).
std::string make_underline(uint32_t col, size_t underline_len,
                            size_t gutter_width, char marker) {
    std::ostringstream out;
    out << std::string(gutter_width, ' ') << " | "
        << std::string(col, ' ');
    for (size_t i = 0; i < underline_len; i++) out << marker;
    return out.str();
}

// Renders one span's snippet block:
//
//   |
// 2 | pulse f() -> int {
//   | ^^^^^^^^^^^^^^^^^
//   ...
// 5 |   return 2
//   | ^^^^^^^^^^
//   |
//
// Single-line span: first line only, underline of
// `underline_len` markers at the start column (the historical
// rendering, byte for byte).  Multi-line span: first line
// underlined from the start column to end of line, a `...`
// continuation marker when whole lines are skipped between
// first and last, last line underlined from column 1 to the
// span's exclusive end column.  Splitting a multi-line range
// into per-line underline segments is what Clang's
// TextDiagnostic does; showing first/last with an elision
// marker instead of every touched line is this renderer's
// own choice, so a whole-pulse span stays a short block.
// Nothing is emitted when the first line's text is unknown.
void render_snippet(std::ostringstream& out, const Span& span,
                     uint32_t underline_len, char marker,
                     const std::string& first, const std::string& last,
                     const std::string& color, const std::string& reset) {
    if (first.empty()) return;
    const bool multi = span.is_multiline() && !last.empty();
    const std::string first_no = std::to_string(span.line);
    const std::string last_no = std::to_string(span.last_line());
    const size_t gutter = multi
        ? std::max(first_no.size(), last_no.size())
        : first_no.size();
    auto pad = [&](const std::string& no) {
        return std::string(gutter - no.size(), ' ') + no;
    };
    // Column is 1-based in Span; the underline needs the
    // 0-based offset into the source line.
    const uint32_t col0 = span.col > 0 ? span.col - 1 : 0;

    out << std::string(gutter, ' ') << " |\n";
    out << pad(first_no) << " | " << first << "\n";
    if (!multi) {
        out << color << make_underline(col0, underline_len, gutter, marker)
            << reset << "\n";
    } else {
        const size_t to_eol = col0 < first.size()
            ? first.size() - col0 : 1;
        out << color << make_underline(col0, to_eol, gutter, marker)
            << reset << "\n";
        if (span.last_line() > span.line + 1)
            out << std::string(gutter, ' ') << " ...\n";
        out << pad(last_no) << " | " << last << "\n";
        // end_col is exclusive: markers cover columns
        // 1 .. end_col-1 of the last line.  Some nodes record
        // no usable column (a forge field's span is line-only),
        // leaving end_col <= 1; then the underline runs to the
        // last line's final non-space character instead of
        // collapsing to a single marker.
        size_t tail;
        if (span.end_col > 1) {
            tail = span.end_col - 1;
        } else {
            tail = last.size();
            while (tail > 0 && (last[tail - 1] == ' ' ||
                                last[tail - 1] == '\t'))
                tail--;
            if (tail == 0) tail = 1;
        }
        out << color << make_underline(0, tail, gutter, marker)
            << reset << "\n";
    }
    out << std::string(gutter, ' ') << " |\n";
}

// The text of 1-based line `line` in file `path`, "" when the
// file or line cannot be read.
std::string read_line(const std::string& path, uint32_t line) {
    if (path.empty() || line == 0) return "";
    std::ifstream f(path);
    std::string text;
    for (uint32_t ln = 1; std::getline(f, text); ln++)
        if (ln == line) return text;
    return "";
}

} // namespace

DiagSource read_diag_source(const Diagnostic& d) {
    DiagSource src;
    src.primary_first = read_line(d.span.file, d.span.line);
    if (d.span.is_multiline())
        src.primary_last = read_line(d.span.file, d.span.last_line());
    if (d.has_secondary) {
        src.secondary_first =
            read_line(d.secondary_span.file, d.secondary_span.line);
        if (d.secondary_span.is_multiline())
            src.secondary_last = read_line(d.secondary_span.file,
                                           d.secondary_span.last_line());
    }
    return src;
}

std::string format_diagnostic(const Diagnostic& d,
                               const std::string& source_line,
                               bool use_color) {
    DiagSource src;
    src.primary_first = source_line;
    return format_diagnostic(d, src, use_color);
}

std::string format_diagnostic(const Diagnostic& d,
                               const DiagSource& source,
                               bool use_color) {
    std::ostringstream out;
    const std::string reset = use_color ? "\033[0m" : "";
    const std::string color = use_color ? severity_color(d.severity) : "";
    const std::string bold  = use_color ? "\033[1m" : "";

    // Header: "error[XP2001]: message"
    out << color << severity_str(d.severity);
    if (!d.code.empty()) out << "[" << d.code << "]";
    out << reset << bold << ": " << d.message << reset << "\n";

    // Location: "  --> main.xp:2:14"
    std::string file = d.span.file.empty() ? "<unknown>" : d.span.file;
    out << "  --> " << file << ":" << d.span.line << ":" << d.span.col << "\n";

    // Primary source snippet, if the caller supplied line text.
    render_snippet(out, d.span, d.underline_len, '^',
                   source.primary_first, source.primary_last,
                   color, reset);

    // Secondary location, e.g. "previous definition here",
    // with its own snippet when the source is available.
    if (d.has_secondary) {
        std::string sfile = d.secondary_span.file.empty() ? "<unknown>" : d.secondary_span.file;
        out << "  --> " << sfile << ":" << d.secondary_span.line
            << ":" << d.secondary_span.col;
        if (!d.secondary_label.empty()) out << " (" << d.secondary_label << ")";
        out << "\n";
        render_snippet(out, d.secondary_span, 1, '-',
                       source.secondary_first, source.secondary_last,
                       color, reset);
    }

    // Suggested replacement: literal text for the primary
    // span (an IDE / `xphage fix` may offer it; the compiler
    // itself never rewrites source).
    if (d.suggested_replacement.has_value()) {
        out << "  = " << (use_color ? severity_color(Severity::Help) : "")
            << "suggestion" << reset << ": replace with `"
            << *d.suggested_replacement << "`\n";
    }

    // Help / suggestion line
    if (d.help.has_value()) {
        out << "  = " << (use_color ? severity_color(Severity::Help) : "")
            << "help" << reset << ": " << *d.help << "\n";
    }

    return out.str();
}

// ── --explain registry ────────────────────────────────────────────
// One entry per diagnostic code the compiler can emit. The text
// teaches: what the code means, a minimal wrong shape, and the
// usual fix. Keep in sync when adding a code — the golden suite
// checks that every code used in the sema sources has an entry
// reachable via `xphage --explain XPxxxx`.
namespace {

struct Explanation { const char* code; const char* title; const char* body; };

const Explanation kExplanations[] = {
    {"XP1000", "syntax error",
     "The lexer or parser could not read this part of the program.\n"
     "The message names what was expected and what was found.\n"
     "Common shapes: a missing `}` or `)`, a probe arm written\n"
     "`Pattern => ...` instead of `diverge Pattern -> ...`, or a\n"
     "keyword used where a name was expected."},
    {"XP2001", "cannot find value in this scope",
     "A name is used that was never declared (or is out of scope).\n"
     "Check the spelling — the compiler suggests a close match when\n"
     "one exists. If the name comes from the standard library, its\n"
     "module must be linked first, e.g. ~link \"json\" for Json.\n\n"
     "    atom counter = 1\n"
     "    beam countr        // XP2001: did you mean `counter`?"},
    {"XP2002", "cannot find function in this scope",
     "A call names a pulse that does not exist in this scope.\n"
     "Check the spelling, or link the standard library module that\n"
     "provides it: ~link \"json\" provides json_parse, ~link \"core\"\n"
     "provides option_unwrap_or, and so on."},
    {"XP2003", "value is not callable",
     "Only pulses and closures (type `pulse(...) -> ...`) can be\n"
     "called. This value has a different type, so `x(...)` cannot\n"
     "work; call a pulse/closure, or use the value directly."},
    {"XP2004", "wrong number of arguments",
     "The call supplies a different number of arguments than the\n"
     "pulse, method, closure, or enum variant declares. The help\n"
     "line lists the expected parameter types."},
    {"XP2010", "duplicate definition",
     "The same name is defined twice at the top level. Rename one\n"
     "definition, or remove the duplicate. (A signature-only pulse\n"
     "in .xh plus its body in .xp0 is one definition, not a\n"
     "duplicate; two bodies are.)"},
    {"XP2011", "conflicting declaration",
     "A declaration conflicts with an earlier one of the same name\n"
     "(for example a forge and a pulse sharing a name). Rename one."},
    {"XP2012", "type argument does not satisfy its bound",
     "A generic type parameter declares a nexus bound (`<T: Ord>`)\n"
     "and the concrete type used here does not implement it.\n"
     "Add `impl Ord for YourType { ... }`, or use a type that\n"
     "already satisfies the bound."},
    {"XP2013", "generic type argument mismatch",
     "One type parameter must be one concrete type everywhere in a\n"
     "call. An earlier argument already fixed it and this argument\n"
     "disagrees:\n\n"
     "    ~link \"json\"\n"
     "    ~link \"core\"\n"
     "    atom o = json_get(Json.Null, \"x\")   // Option<Json>: T = Json\n"
     "    beam option_unwrap_or(o, 5)          // XP2013: expected Json, found int\n\n"
     "Pass a fallback of the fixed type (Json.Null), or change the\n"
     "earlier argument."},
    {"XP2014", "nexus used as a type",
     "A nexus is a compile-time contract, not a value type; there\n"
     "is no dynamic dispatch through a nexus-typed variable.\n"
     "Write a generic bound instead: `pulse f<T: Animal>(x: T)`."},
    {"XP2015", "impl is missing a required method",
     "`impl Nexus for Type` must provide every nexus method that\n"
     "has no default body. Add the missing method to the impl."},
    {"XP2016", "unknown nexus",
     "A bound or impl names a nexus that was never declared.\n"
     "Declare it with `nexus Name { ... }` or fix the name."},
    {"XP2017", "impl method signature does not match the nexus",
     "A method in an impl has a different arity, parameter type,\n"
     "return type, or self-ness than the nexus declares. Match the\n"
     "nexus declaration exactly (with Self = the impl's type)."},
    {"XP2018", "method is not a member of the nexus",
     "An `impl Nexus for Type` block may only contain the nexus's\n"
     "methods. Move extra methods to an inherent `impl Type { ... }`."},
    {"XP2019", "no such variant, method, or associated function",
     "The named enum variant, method, or associated function does\n"
     "not exist on that type. Check the spelling and the type."},
    {"XP2022", "duplicate or overlapping impl of a nexus for a type",
     "Coherence: each (nexus, type) pair has exactly one impl, so\n"
     "method resolution never has to choose. This type already\n"
     "implements this nexus — a generic impl (`impl<T> N for\n"
     "Box<T>`) overlaps a concrete one (`impl N for Box<int>`)\n"
     "and an alpha-renamed generic (`Box<U>`), because some\n"
     "type matches both. Merge the methods into the first\n"
     "impl or delete one of the two."},
    {"XP2023", "orphan impl of a nexus for a type",
     "An impl may live only where the nexus or the type is\n"
     "defined. Implementing a stdlib nexus (Display, Cmp, ...)\n"
     "for a primitive, builtin or stdlib type in your own code\n"
     "is an orphan: the stdlib could add that impl itself, and\n"
     "then two impls would compete. Wrap the value in your own\n"
     "forge and implement the nexus for that, or define your\n"
     "own nexus for the foreign type."},
    {"XP2021", "signature does not match its definition",
     "A signature-only pulse (the .xh declaration) and the pulse\n"
     "with a body (the .xp0 definition) must agree on async-ness,\n"
     "type parameters, parameter types, and return type. Make them\n"
     "match exactly, or delete the signature and keep only the\n"
     "definition:\n\n"
     "    // logic.xh\n"
     "    pulse greet(name: str) -> str\n"
     "    // main.xp0\n"
     "    pulse greet(name: str) -> str { return \"hi \" + name }"},
    {"XP2020", "shadowing a previous declaration (warning)",
     "A new binding reuses a name already declared in the same\n"
     "scope. This is allowed, but the earlier binding becomes\n"
     "unreachable; rename one if that was not intended."},
    {"XP2030", "cannot assign to an atom",
     "`atom` bindings do not change after declaration. Use\n"
     "`shadow` for a value that needs to change:\n\n"
     "    shadow count = 0\n"
     "    count = count + 1"},
    {"XP2040", "`?` outside a pulse",
     "The `?` operator returns early from the enclosing pulse, so\n"
     "it needs one. Move the expression into a pulse, or handle\n"
     "the Result/Option with `probe`."},
    {"XP2041", "`?` in a pulse that does not return Result/Option",
     "`?` propagates the failure case as the pulse's own return\n"
     "value, so the pulse must return a Result- or Option-like\n"
     "enum. Change the return type, or handle the value with\n"
     "`probe` / unwrap_or instead."},
    {"XP2042", "`?` applied to a non-Result/Option value",
     "`?` only unwraps Result-like (Ok/Err) or Option-like\n"
     "(Some/None) enums. This value has a different type."},
    {"XP2043", "`?` shape does not match the return shape",
     "`?` does not convert between Result and Option. A pulse\n"
     "returning Result needs `?` on a Result; returning Option\n"
     "needs `?` on an Option. Convert explicitly first\n"
     "(option_ok_or / result_to_option in ~link \"core\")."},
    {"XP2044", "`?` error type does not match the return error type",
     "The propagated Err payload type differs from the enclosing\n"
     "pulse's Err type, and `?` does not convert between error\n"
     "types. Map the error first, or align the two types."},
    {"XP2045", "`?` inside an f-string interpolation",
     "Bind the value first, then interpolate it:\n"
     "`atom v = expr?` and then f\"{v}\"."},
    {"XP2050", "sized numeric type mismatch",
     "There is no implicit conversion between sized numeric types\n"
     "(i8, i32, u64, f32, ...). Convert explicitly with\n"
     "`cast(x, TargetType)`."},
    {"XP2051", "literal out of range for its type",
     "The literal does not fit the sized type it is used as.\n"
     "Use a wider type or a smaller literal."},
    {"XP2052", "unary `-` on an unsigned type",
     "Negating an unsigned value has no meaning. Cast to a signed\n"
     "type first if the value can be negative."},
    {"XP2053", "bitwise/shift operator on a float",
     "Bitwise operators and shifts work on integers. Cast the\n"
     "float to an integer type first, or use arithmetic."},
    {"XP2054", "float literal with an integer suffix",
     "A literal like `1.5i32` mixes a float value with an integer\n"
     "suffix. Use a float suffix (f32/f64) or an integer literal."},
    {"XP2055", "operator not defined for char",
     "`char` is a Unicode scalar value, not a number. Convert\n"
     "with cast(c, int) if you need arithmetic on the codepoint."},
    {"XP2056", "invalid cast involving char",
     "Only integer types cast to/from `char`. Convert through an\n"
     "integer type in two steps if needed."},
    {"XP2057", "str has no such method",
     "The method name is not one of str's builtin methods\n"
     "(len, byte_at, char_at, slice, ...). For richer string\n"
     "work, ~link \"string\"."},
    {"XP2058", "str method called with wrong arity",
     "A builtin str method was called with the wrong number of\n"
     "arguments. The message states how many it takes."},
    {"XP2059", "indexing is only supported on Vec",
     "`v[i]` works on Vec only. For str use byte_at/char_at/slice;\n"
     "for Map use .get(key)."},
    {"XP2060", "closure parameter type cannot be inferred",
     "A closure parameter needs a type: annotate it\n"
     "(`|x: int| x * 2`) or give the binding a function type\n"
     "(`atom f: pulse(int) -> int = |x| x * 2`)."},
    {"XP2061", "top-level closure with an explicit pulse main",
     "Top-level statements do not run when `pulse main` exists, so\n"
     "a top-level closure binding would never be created. Move the\n"
     "closure inside main, or make it a named pulse."},
    {"XP2062", "variable from another pulse used here",
     "Locals live in exactly one pulse. Pass the value in as a\n"
     "parameter, return it, capture it in a closure created in the\n"
     "same pulse, or make it a global/flux."},
    {"XP2063", "closure stored where it cannot live yet",
     "A closure cannot be stored in a global/const/flux yet.\n"
     "Bind it with atom/shadow inside a pulse, store it in a forge\n"
     "field or a Vec, or use a named pulse."},
    {"XP2064", "closure used where closures cannot go",
     "Closures have no equality or ordering, so they cannot be\n"
     "compared, used as Map keys or Set elements, or combined\n"
     "with arithmetic operators. Call the closure and use the\n"
     "result instead."},
    {"XP2065", "mismatched types",
     "A value's type does not match the type required here\n"
     "(argument, assignment, initializer, return, or field).\n"
     "The message names the expected and found types; composite\n"
     "types must match in full (Vec<str> is not Vec<int>)."},
    {"XP2066", "closure cannot capture itself",
     "Captures snapshot values at creation, before the binding\n"
     "exists, so a closure cannot refer to itself. Use a named\n"
     "pulse for recursion."},
    {"XP2067", "closure has no printable/field value",
     "A closure cannot be beamed, interpolated, or have fields\n"
     "read. Call it and use the result: `beam f(21)`."},
    {"XP2068", "generic/extern/async pulse used as a value",
     "Only a plain concrete pulse can be used as a closure value.\n"
     "Wrap it: `|x: int| the_pulse(x)` with concrete types."},
    {"XP2069", "pulse cannot be used as a closure value",
     "This pulse (builtin, extern, or async) cannot be a closure\n"
     "value directly. Wrap it in a closure that calls it."},
    {"XP2070", "declaration inside a pulse",
     "forge/enum/nexus/impl/pulse declarations live at the top\n"
     "level (or in a realm, or the .xh logic layer) and are shared\n"
     "by the whole program — they are not scoped to one pulse.\n"
     "Move the declaration out; for a local function, bind a\n"
     "closure instead: `atom f = |x: int| ...`."},
    {"XP2071", "unknown or missing ~link module",
     "~link names a standard library module (core, io, math,\n"
     "string, collections, net, os, crypt, ai, solver, json), a\n"
     "package, or a file path. This name is one edit away from a\n"
     "stdlib module, so it is probably a typo; otherwise the\n"
     "module file could not be found under library/."},
    {"XP2072", "declared-only stdlib module function",
     "The `ai` and `solver` modules are signature surfaces only: "
     "their pulses are declared so the API design is visible, but "
     "there is no implementation behind them yet (ai needs a model "
     "runtime; solver is a long-term roadmap item). Calling one "
     "is a hard error here, at compile time, rather than a linker "
     "error or a silent stub answer. Remove the call, or implement "
     "the operation in your own code / a package."},
    {"XP2073", "beaming a non-printable value",
     "`beam` prints numbers, bool, char and str. Aggregates --\n"
     "Vec, Map, Set, a forge, an enum, a tuple -- have no direct\n"
     "printed form, so beaming one is a compile-time error on\n"
     "every backend rather than a backend-specific failure.\n"
     "Beam a field or element (`beam p.x`, `beam v.len()`), probe\n"
     "the value and beam inside the arm, or format the parts you\n"
     "want into an f-string."},
    {"XP2074", "unsupported Map key / Set element type",
     "Map keys and Set elements must have a sound hash and\n"
     "ordering on every backend: int-family, bool, char, str,\n"
     "or a forge/enum/tuple of those. Float keys have no sound\n"
     "equality (NaN), and container keys (Vec/Map/Set) cannot\n"
     "be hashed by content in the runtime tables. Key by an\n"
     "int or str derived from the value instead:\n\n"
     "    shadow m: Map<str, int> = spawn Map<str, int> {}"},
    {"XP2075", "tuple index out of range",
     "Tuple elements are read positionally (t.0, t.1, ...) and\n"
     "the index must exist. The message states how many\n"
     "elements the tuple has. For a forge, read fields by name;\n"
     "for a Vec, use .get(i) (bounds-checked at runtime)."},
    {"XP2076", "closure shape cannot cross an extern boundary",
     "Only one closure shape has a C ABI: a `pulse() -> int`\n"
     "parameter, passed as a refcounted task box (the shape\n"
     "the task module is built on). Other closure parameters\n"
     "and closure returns cannot cross `extern \"C\"`. Wrap the\n"
     "work in a `pulse() -> int` closure that captures what it\n"
     "needs, or pass plain data across."},
    {"XP2077", "type has no C ABI layout for extern",
     "Struct-by-value FFI works for a forge whose fields are\n"
     "recursively C-representable: sized integers, int/float/\n"
     "f32, bool, char, raw pointers and nested forges, laid out\n"
     "exactly as the equivalent C struct on every backend\n"
     "(SysV x86_64, AAPCS64 and Windows x64 classification).\n"
     "A str/Vec/Map/Set/enum/closure field, or a container or\n"
     "tuple parameter/return, has no such layout. Pass a handle,\n"
     "an index, or an encoded str across instead."},
    {"XP2078", "for loop over a non-iterable value",
     "`for` iterates a Vec or a range (`0..n`) only. A Map, Set,\n"
     "str or scalar has no iteration order the backends agree on,\n"
     "so iterating one directly is rejected here instead of\n"
     "failing (or silently doing nothing) in a backend:\n\n"
     "    for k in m { ... }        // XP2078: m is a Map\n"
     "    for k in m.keys() { ... } // snapshot of the keys\n"
     "    for v in m.values() { ... }\n"
     "    for x in s.to_vec() { ... }  // Set snapshot\n"
     "    for i in 0..text.len() { ... text.char_at(i) ... }"},
    {"XP2079", "control transfer escapes a finally block",
     "A `finally` block runs while another exit from its "
     "`vortex` statement is already in flight — normal "
     "completion, `return`, `break`, `continue` or `?` "
     "propagation. A `return`, `break`, `continue`, `?` or "
     "`yield` inside the finally block would silently replace "
     "that exit (in Java it replaces the return value; here it "
     "is rejected so the exit you wrote is the exit you get). "
     "Record the outcome in a variable declared before the "
     "vortex and act on it after the statement:\n\n"
     "    shadow failed = false\n"
     "    vortex { work() } finally { failed = check() }\n"
     "    if failed { return 1 }"},
    {"XP2080", "construct not supported by this backend",
     "The construct is real XPhage, but the selected backend "
     "cannot honour its meaning yet, so compilation stops here "
     "instead of silently changing what the program does:\n\n"
     "    yield x              // generators: no backend yet\n"
     "    quantum { work() }   // transpiler backend only\n"
     "    vortex { work() } catch (e) { recover() }\n"
     "                         // transpiler backend only\n\n"
     "Use --backend=transpiler for quantum/catch, the `task` "
     "stdlib module for OS threads on every backend, and a Vec "
     "or callback instead of yield. `finally` without catch "
     "works on every backend."},
    {"XP2100", "declarative .xui lowering error",
     "A declarative .xui screen (fusion Name { ... }) is lowered\n"
     "by the compiler to Fusion builder-API calls. XP2100 covers\n"
     "the whole lowering: unknown components or weave modifiers,\n"
     "vision-book vocabulary the engine cannot lower yet (strand,\n"
     "Canvas, Layer, .elevation, Toggle/Slider flux bindings,\n"
     "Image file paths), absorb bodies outside the flux-assignment\n"
     "subset, and a .xui build with no Fusion engine modules. The\n"
     "message names the exact construct and the supported spelling;\n"
     "nothing is silently dropped or approximated."},
    {"XP3001", "use of moved value",
     "Passing a value to an `own` parameter moves ownership to the\n"
     "callee; the caller no longer owns it:\n\n"
     "    pulse consume(xs: own Vec<int>) -> int { return xs.len() }\n"
     "    beam consume(scores)\n"
     "    beam scores.len()      // XP3001: scores was moved\n\n"
     "Use `ref Vec<int>` if the callee only reads it, bind a copy\n"
     "before the call, or assign a fresh value first. Scalars\n"
     "(int, float, bool, char) copy and never move. Binding a\n"
     "value to an `own` name moves it the same way, and moving\n"
     "one field/element (`take(h.items)`, `take(vv[0])`) is a\n"
     "partial move: that place is XP3001 to reuse, the remaining\n"
     "fields stay usable, and assigning the place a fresh value\n"
     "makes it usable again."},
    {"XP3002", "double mutable borrow in one call",
     "The same place is borrowed twice in one call and at least\n"
     "one borrow is `mut_ref`/`own`, so the borrows alias: a\n"
     "write through one is visible through the other mid-call.\n"
     "A place is a variable or a field/index path rooted at one\n"
     "(`h.c`, `v[0]`, `v[i]`), and overlapping paths (`h` and\n"
     "`h.c`) alias too, as does a borrow binding of the same\n"
     "value (`shadow r: ref Vec<int> = xs`), and a method\n"
     "receiver aliased by a `mut_ref`/`own` argument\n"
     "(`c.add_other(c)`). Split the call into two steps, or\n"
     "bind a copy for one side. Two `ref` borrows (shared reads)\n"
     "are fine."},
    {"XP3004", "move of a loop-external value inside a loop",
     "Passing a value declared outside a loop to an `own`\n"
     "parameter inside the loop moves it on the first iteration;\n"
     "the second iteration would use a moved value:\n\n"
     "    while i < 2 { beam consume(scores) }  // XP3004\n\n"
     "Use `ref T` if the callee only reads it, bind a fresh copy\n"
     "inside the loop body, or move the declaration into the loop."},
    {"XP3003", "mutation through a read-only ref",
     "`ref T` is a read-only borrow: assigning through it,\n"
     "calling a mutating method on it (a builtin like `push`, or\n"
     "a user method that assigns `self` fields), or upgrading it\n"
     "to `mut_ref T` — as a call argument, a binding, an\n"
     "assignment or a return value — would change the caller's\n"
     "value behind a signature that promises not to. The\n"
     "qualifier lattice only downgrades: `own`/`mut_ref` may be\n"
     "passed as `ref`, never the reverse. An index element\n"
     "(`vv[0]`) cannot be a `mut_ref` either: an element read is\n"
     "a copy, so writes through it would be lost. Declare the\n"
     "parameter `mut_ref T` if mutation is intended, or bind a\n"
     "local copy with `shadow`."},
    {"XP3005", "returning a ref to a local value",
     "A `ref`/`mut_ref` return borrows storage owned by someone\n"
     "else. A local is destroyed when the pulse returns, so a\n"
     "ref to it (or to a field/element of it, or to a spawn\n"
     "temporary) would dangle:\n\n"
     "    pulse bad() -> ref Vec<int> {\n"
     "        shadow xs: Vec<int> = spawn Vec<int> {}\n"
     "        return xs        // XP3005: xs dies here\n"
     "    }\n\n"
     "Forwarding does not help: `return ident(xs)`, where ident\n"
     "returns a ref to its parameter, dangles exactly like\n"
     "`return xs`, and so does returning a ref to a by-value\n"
     "parameter (this pulse's own copy). Provenance is tracked\n"
     "through calls and bindings.\n\n"
     "Return the value itself (`-> Vec<int>`) so the caller\n"
     "owns a copy, or take the value as a `ref` parameter and\n"
     "return a ref to that — `ref`/`mut_ref` parameter, `self`\n"
     "and global storage outlives the call, so those refs are\n"
     "fine."},
    {"XP3006", "moving a borrowed value into `own`",
     "An `own` parameter takes ownership: the callee owns the\n"
     "value and frees it. A `ref`/`mut_ref` parameter (or `self`,\n"
     "or a field/element/ref binding rooted at one) is only\n"
     "borrowed from the caller, so moving it into `own` would\n"
     "free the caller's value out from under them:\n\n"
     "    pulse take(v: own Vec<int>) -> int { ... }\n"
     "    pulse fwd(v: ref Vec<int>) -> int {\n"
     "        return take(v)   // XP3006: v is borrowed\n"
     "    }\n\n"
     "Provenance is tracked through fields, elements, ref\n"
     "bindings and calls returning a ref, so forwarding the\n"
     "borrow does not hide it. The same rule covers returning a\n"
     "borrowed value as `own` and binding it to an `own` name.\n\n"
     "Pass `ref` if the callee only reads the value, or bind a\n"
     "copy first (`shadow copy = v`) and move the copy — a copy\n"
     "is owned by this pulse, so giving it away is fine. A local\n"
     "`ref`/`mut_ref` binding is borrowed storage too, even when\n"
     "it borrows a local: it cannot be moved into `own` either."},
    {"XP3007", "stored borrow: `ref`/`mut_ref` cannot be stored",
     "`ref` and `mut_ref` are boundary qualifiers: they say how a\n"
     "value is borrowed across a pulse boundary (a parameter, a\n"
     "return type) or aliased by a local binding. They are not a\n"
     "storable type, so a forge field, enum payload, global/flux/\n"
     "const, container element or tuple element cannot hold one:\n\n"
     "    forge Holder { items: ref Vec<int> }   // XP3007\n"
     "    shadow xs: Vec<ref int> = spawn Vec<ref int> {}  // XP3007\n\n"
     "A stored borrow has no owner and no lifetime the compiler\n"
     "can check, and the backends disagreed about it (raw C++\n"
     "reference errors on some, a silently stored pointer on\n"
     "others). Store the owned value instead -- `Vec<int>` copies\n"
     "under XPhage value semantics, and `own Vec<int>` spells the\n"
     "owned storage explicitly -- or keep the borrow at the\n"
     "boundary where it belongs: pass `ref Vec<int>` as a\n"
     "parameter, return `ref Vec<int>`, or bind it locally with\n"
     "`shadow r: ref Vec<int> = xs`. A closure type may still\n"
     "take and return borrows (`pulse(ref Vec<int>) -> int`)\n"
     "wherever the closure itself is stored."},
    {"XP3008", "invalidated borrow or container iteration",
     "Two shapes invalidate a borrow the compiler is tracking:\n\n"
     "    for x in xs { xs.push(9) }   // mutating while iterating\n"
     "    for k in m.keys() { m.set(k, 0) }\n"
     "    shadow r: ref Vec<int> = xs\n"
     "    beam take(xs)                // xs moves into `own`\n"
     "    beam r.len()                 // r's origin is gone\n\n"
     "Changing a container during iteration (push/pop/set/\n"
     "remove/clear, a mutating method, a `mut_ref` argument, an\n"
     "assignment or a move naming the iterated place) makes the\n"
     "iteration observe a container that no longer matches what\n"
     "it started over. Collect the changes and apply them after\n"
     "the loop, iterate a snapshot copy, or build a new\n"
     "container. Iterating `m.keys()`/`m.values()` counts as\n"
     "iterating `m`. For a borrow whose origin moved, bind a\n"
     "copy before the move or re-borrow afterwards."},
    {"XP3009", "aggregate escapes its capsule",
     "A `capsule` block is a memory region: aggregate values\n"
     "(str, Vec, Map, Set, forge, enum, closure) allocated inside\n"
     "it live in an arena and are released in bulk when the\n"
     "capsule ends. Nothing aggregate may escape, or it would\n"
     "point into released arena memory:\n\n"
     "    shadow out = \"\"\n"
     "    capsule request {\n"
     "        atom body = build_response()\n"
     "        out = body          // XP3009\n"
     "    }\n\n"
     "Scalars and output cross the boundary freely, and compound\n"
     "str append (`out += body`) copies bytes into the target's\n"
     "own buffer, so it is allowed. The same rule covers\n"
     "returning or yielding an aggregate from inside a capsule,\n"
     "pushing one into an outer container, passing one to a\n"
     "pulse that stores it, to a callee with no inferred region\n"
     "summary (a closure value or unknown method — it may store\n"
     "the value beyond the call), to an extern (FFI) function,\n"
     "or to a task, and starting `quantum`/`absorb` inside a\n"
     "capsule. Values from an outer region cross freely.\n"
     "Compute a scalar result inside and store that, beam the\n"
     "value inside, or allocate outside the capsule and mutate\n"
     "it there. `xphage --allocation-report` shows how every\n"
     "aggregate binding was classified."},
    {"XP3010", "FFI capability outside the Engine zone",
     "Tri-modular files are trust zones. The\n"
     "Logic (.xh) and UI (.xui) zones may not declare or call\n"
     "`extern` pulses: foreign code cannot be checked by the\n"
     "compiler, so it lives in the Engine zone (.xp0), behind a\n"
     "safe XPhage pulse whose signature crosses the boundary by\n"
     "copy, `own`, `ref`, or generational handle. The standard\n"
     "library wraps its own extern surface the same way and is\n"
     "counted, not warned about, in `xphage --unsafe-report`.\n"
     "Findings are warnings by default so existing projects keep\n"
     "building; `--zone=strict` makes them errors."},
    {"XP3011", "unsafe or raw pointer outside the Engine zone",
     "`unsafe { ... }` blocks, raw pointer types (`*mut T`,\n"
     "`*const T`), address-of (`&x`) and dereference (`*p`) are\n"
     "Engine-zone (.xp0) capabilities. In Logic (.xh) or UI\n"
     "(.xui) they would let unchecked memory access into the\n"
     "zones the compiler is meant to prove safe. Move the raw\n"
     "work into .xp0 and cross back with a copy, `own`, `ref`,\n"
     "or a generational handle. Warnings by default;\n"
     "`--zone=strict` promotes them to errors."},
    {"XP3012", "ambient authority outside the Engine zone",
     "`bypass`/`proc` (shell), `env` (environment), `glob`\n"
     "(filesystem) and `ether` (network) are ambient authority:\n"
     "power a pulse gets without it appearing in its signature.\n"
     "Logic (.xh) and UI (.xui) zones stay pure and testable, so\n"
     "these live in Engine (.xp0) and their results cross the\n"
     "boundary as ordinary data. Warnings by default;\n"
     "`--zone=strict` promotes them to errors."},
    {"XP3013", "declaration in the wrong trust zone",
     "Each tri-modular file has one job: .xh declares logic\n"
     "(forge, nexus, pulse signatures and bodies), .xui declares\n"
     "screens and `flux` state, .xp0 executes. Top-level\n"
     "execution statements in .xh/.xui, or a UI declaration in\n"
     ".xh, blur that boundary. Move execution into a pulse body\n"
     "or the .xp0 file, and screens into .xui. This is the coded\n"
     "form of the long-standing layer warnings; `--zone=strict`\n"
     "promotes it to an error."},
    {"XP3014", "mutable alias crosses a trust zone",
     "Data crosses a zone boundary by value copy, owned transfer\n"
     "(`own`), immutable share (`ref`), generational handle, or\n"
     "an Engine-zone FFI capsule. A `mut_ref` return from Logic\n"
     "(.xh) or UI (.xui), or a `mut_ref` parameter into UI, hands\n"
     "another zone a mutable alias of data it does not own, so\n"
     "neither side can prove who mutates what. A `mut_ref`\n"
     "parameter into Logic is a declared lend and stays legal.\n"
     "Warnings by default; `--zone=strict` promotes them to\n"
     "errors."},
    {"XP3015", "task/Echo child touches a mutable global",
     "A child task runs concurrently with its parent. Reading or\n"
     "writing a mutable global or `flux` from the child races\n"
     "with any parent access: two threads, one write, no\n"
     "synchronization ordering. Snapshot\n"
     "captures copy values into the child and are safe;\n"
     "immutable globals and consts may be read freely. Share\n"
     "changing state through a channel, atomic, mutex or\n"
     "generational handle instead. This is a compile-time\n"
     "proof for the shapes the compiler can see; a closure\n"
     "forwarded through a parameter and foreign code behind\n"
     "a contract remain trusted boundaries."},
    {"XP3016", "mutable alias or raw pointer captured by a task",
     "Closures capture snapshot copies, so ordinary values cross\n"
     "into a child task safely. A `ref`/`mut_ref` capture is\n"
     "different: it aliases the parent's storage, so parent and\n"
     "child can mutate the same value concurrently. A raw\n"
     "pointer capture has the same problem with no ownership\n"
     "at all. Bind a snapshot copy with `atom` first, share\n"
     "immutable data, or communicate through a channel, atomic,\n"
     "mutex or generational handle."},
    {"XP3017", "FFI contract malformed or provably violated",
     "An extern pulse may declare its boundary:\n"
     "  contract { nonnull(p) length(p, n) owner(caller)\n"
     "             free(none) thread(safe) callback(scoped) }\n"
     "Clauses must name real parameters of the right kind and\n"
     "use the declared vocabulary (owner/free/thread/callback/\n"
     "encoding). A call site that provably violates the\n"
     "contract (literal null into nonnull, negative length) is\n"
     "the same error. The contract is checked where provable\n"
     "and auditable in --unsafe-report; it cannot verify the\n"
     "foreign implementation itself."},
    {"XP3018", "pointer/callback extern with no FFI contract",
     "An extern pulse crossing a raw pointer or callback with\n"
     "no `contract { ... }` clause leaves nullability, length,\n"
     "ownership, freeing, thread-safety and callback lifetime\n"
     "undeclared. This is a warning so\n"
     "existing bindings keep building; declare the contract\n"
     "and wrap the call in a safe pulse (Engine zone or\n"
     "stdlib), using the `ffi` module's callback guard when\n"
     "foreign code stores the callback."},
    {"XP3019", "value shared with a task is not Sync",
     "Send and Sync are different questions. A snapshot copy\n"
     "crossing into one child task must be Send; a value that\n"
     "stays shared with the parent — a closure environment\n"
     "called from several tasks, a work closure invoked\n"
     "concurrently (task_map_int, the concurrent HTTP handler),\n"
     "a closure-typed field, an immutable global — must be\n"
     "Sync: safe to share between threads. Closure environments\n"
     "are shared by snapshot copies and may mutate captures, so\n"
     "a closure that mutates a captured aggregate or scalar is\n"
     "not Sync, while one capturing only scalars, str or\n"
     "read-only data is. The compiler derives both properties\n"
     "structurally from fields, elements and captures; no\n"
     "annotation is written. Spawn the closure directly (its\n"
     "captures are then judged as Send), capture immutable\n"
     "data, or share through a channel, atomic or mutex."},
    {"XP3020", "loan invalidated while still live",
     "A local `ref`/`mut_ref` binding is a loan over its origin\n"
     "place, live until its last use on each path (Polonius-style\n"
     "loan liveness: branches join, loops are a fixpoint, so a\n"
     "borrow used on only one branch does not block mutation on\n"
     "the other; inside one statement, program points are\n"
     "ordered, so a use after the mutation in the same\n"
     "statement counts and a use before it does not). Mutating\n"
     "or reassigning the origin while the\n"
     "loan is live afterwards would leave the loan observing\n"
     "stale storage. Mutating through a local `mut_ref` loan is\n"
     "also XP3020: a local borrow binding is a snapshot, not an\n"
     "alias, so the write would be silently lost. Use the loan\n"
     "before the mutation, re-borrow after it, mutate the origin\n"
     "directly or through a `mut_ref` parameter, or bind a plain\n"
     "copy when a snapshot is what you want."},
    {"XP3021", "local loan flows into a placeholder origin",
     "A placeholder origin stands for the unknown loans behind\n"
     "a `ref`/`mut_ref` parameter, `self`, or a borrow return\n"
     "(the Polonius placeholder rule). A local loan flowing\n"
     "into a placeholder — returned, assigned or stored into\n"
     "a parameter place, or handed to a callee that stores\n"
     "that parameter — would outlive the local storage it\n"
     "borrows, so it is an illegal subset. Flow between\n"
     "placeholders (a borrow of one parameter stored into\n"
     "another, or returned) is legal, as is escaping a plain\n"
     "copy of the value. No lifetime annotation is written;\n"
     "the origins are inferred."}
};

} // namespace

std::optional<std::string> explain_code(const std::string& code) {
    for (const auto& e : kExplanations) {
        if (code == e.code) {
            return std::string("error[") + e.code + "]: " + e.title + "\n\n" +
                   e.body + "\n";
        }
    }
    return std::nullopt;
}

std::vector<std::string> explainable_codes() {
    std::vector<std::string> codes;
    for (const auto& e : kExplanations) codes.emplace_back(e.code);
    return codes;
}


namespace {
std::string json_escape_str(const std::string& s) {
    std::string out;
    for (unsigned char c : s) {
        switch (c) {
            case '"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            default:
                if (c < 0x20) {
                    const char* hex = "0123456789abcdef";
                    out += "\\u00"; out += hex[c >> 4]; out += hex[c & 15];
                } else out += (char)c;
        }
    }
    return out;
}
std::string span_json(const Span& sp, bool primary,
                      const std::string& label, uint32_t underline) {
    uint32_t line = sp.line ? sp.line : 1;
    uint32_t col = sp.col ? sp.col : 1;
    uint32_t end_line = sp.last_line() ? sp.last_line() : line;
    uint32_t end_col = sp.end_col ? sp.end_col
                       : col + (underline ? underline : 1);
    return "{\"file_name\":\"" + json_escape_str(sp.file) +
        "\",\"line_start\":" + std::to_string(line) +
        ",\"line_end\":" + std::to_string(end_line) +
        ",\"column_start\":" + std::to_string(col) +
        ",\"column_end\":" + std::to_string(end_col) +
        ",\"is_primary\":" + (primary ? "true" : "false") +
        ",\"label\":" + (label.empty() ? std::string("null")
                          : "\"" + json_escape_str(label) + "\"") + "}";
}
} // namespace

std::string diagnostic_to_json(const Diagnostic& d) {
    std::string out = "{\"message\":\"" + json_escape_str(d.message) +
        "\",\"code\":" + (d.code.empty() ? std::string("null")
            : "{\"code\":\"" + json_escape_str(d.code) +
              "\",\"explanation\":null}") +
        ",\"level\":\"" + severity_str(d.severity) + "\",\"spans\":[" +
        span_json(d.span, true, "", d.underline_len);
    if (d.has_secondary)
        out += "," + span_json(d.secondary_span, false,
                               d.secondary_label, 1);
    out += "],\"children\":[";
    bool first = true;
    if (d.help) {
        out += "{\"message\":\"" + json_escape_str(*d.help) +
               "\",\"code\":null,\"level\":\"help\",\"spans\":[],"
               "\"children\":[],\"rendered\":null}";
        first = false;
    }
    if (d.suggested_replacement) {
        if (!first) out += ",";
        out += "{\"message\":\"suggested replacement: " +
               json_escape_str(*d.suggested_replacement) +
               "\",\"code\":null,\"level\":\"help\",\"spans\":[],"
               "\"children\":[],\"rendered\":null}";
    }
    out += "],\"rendered\":\"" +
        json_escape_str(format_diagnostic(d, read_diag_source(d), false)) +
        "\"}";
    return out;
}

} // namespace xphage::diag
