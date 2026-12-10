#!/usr/bin/env python3
"""Oracle generator for the typed-collections golden tests.

Expected values are computed here in Python (Counter / set algebra /
grouping over the same input data), never from the compiler.
Regenerates:
  tests/golden/stdlib/collections_typed.xp    + .expected
      -- the realistic scenario through ~link "collections":
         frequency count, grouping by key, set algebra, dedup,
         sorted enumeration (enumeration order is UNSPECIFIED across
         backends, so the programs print sorted snapshots only).
  tests/golden/stdlib/collections_map_set.xp  + .expected
      -- the builtin method surface directly: Map/Set/Vec methods,
         overwrite semantics, remove counts, clear/is_empty, int and
         str keys, missing-key behaviour via the module's Option
         helpers (never a silent default).
Run: python3 tests/gen/gen_collections_tests.py
"""
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "golden", "stdlib")

WORDS = ["pear", "apple", "pear", "fig", "apple", "pear",
         "plum", "fig", "apple", "kiwi", "plum", "pear"]
CITIES = ["oslo", "lima", "oslo", "quito", "lima", "oslo", "quito"]
TEMPS = [4, 21, 6, 18, 25, 2, 19]
SET_A = ["red", "green", "blue", "amber"]
SET_B = ["green", "amber", "violet"]


def xp_str_vec(name, items):
    lines = [f"    atom {name}: Vec<str> = spawn Vec<str> {{ }}"]
    for it in items:
        lines.append(f'    {name}.push("{it}")')
    return lines


def gen_typed():
    lines, exp = [], []
    lines.append('~link "collections"')
    lines.append('')
    lines.append('pulse show(label: str, o: Option<int>) {')
    lines.append('    probe o {')
    lines.append('        diverge Option.Some(v) -> beam f"{label} some {v}"')
    lines.append('        diverge Option.None -> beam f"{label} none"')
    lines.append('    }')
    lines.append('}')
    lines.append('')
    lines.append('pulse main() {')
    lines += xp_str_vec("words", WORDS)
    lines += xp_str_vec("cities", CITIES)
    lines.append("    atom temps: Vec<int> = spawn Vec<int> { }")
    for t in TEMPS:
        lines.append(f"    temps.push({t})")

    # frequency count, printed in sorted key order
    lines.append("    atom f = freq_of(words)")
    lines.append("    beam f\"distinct {map_len(f)}\"")
    exp.append(f"distinct {len(set(WORDS))}")
    lines.append("    atom fks = map_keys_sorted(f)")
    lines.append("    for i in 0..fks.len() {")
    lines.append("        atom w = fks.get(i)")
    lines.append('        beam f"freq {w} {map_get_or(f, w, 0)}"')
    lines.append("    }")
    freq = Counter(WORDS)
    for w in sorted(freq):
        exp.append(f"freq {w} {freq[w]}")

    # put/remove previous-value semantics
    lines.append('    show("put fig", map_put(f, "fig", 10))')
    exp.append(f"put fig some {freq['fig']}")
    lines.append('    show("put new", map_put(f, "mango", 5))')
    exp.append("put new none")
    lines.append('    show("rm mango", map_remove(f, "mango"))')
    exp.append("rm mango some 5")
    lines.append('    show("rm ghost", map_remove(f, "ghost"))')
    exp.append("rm ghost none")
    lines.append('    atom figv = map_get_or(f, "fig", -1)')
    lines.append('    beam f"fig now {figv}"')
    exp.append("fig now 10")

    # grouping by key from parallel vecs
    lines.append("    atom g = group_pairs(cities, temps)")
    lines.append("    atom gks = map_keys_sorted(g)")
    lines.append("    for i in 0..gks.len() {")
    lines.append("        atom city = gks.get(i)")
    lines.append("        atom bucket = g.get(city)")
    lines.append('        beam f"group {city} {bucket.len()} {vec_sum_int(bucket)}"')
    lines.append("    }")
    groups = {}
    for c, t in zip(CITIES, TEMPS):
        groups.setdefault(c, []).append(t)
    for c in sorted(groups):
        exp.append(f"group {c} {len(groups[c])} {sum(groups[c])}")

    # set algebra, printed sorted
    lines += xp_str_vec("va", SET_A)
    lines += xp_str_vec("vb", SET_B)
    lines.append("    atom sa = set_from_vec(va)")
    lines.append("    atom sb = set_from_vec(vb)")
    for label, fn, py in [
        ("union", "set_union(sa, sb)", sorted(set(SET_A) | set(SET_B))),
        ("inter", "set_intersect(sa, sb)", sorted(set(SET_A) & set(SET_B))),
        ("diff", "set_diff(sa, sb)", sorted(set(SET_A) - set(SET_B))),
    ]:
        lines.append(f"    atom {label}v = set_to_sorted_vec({fn})")
        lines.append(f"    for i in 0..{label}v.len() {{")
        lines.append(f'        beam f"{label} {{{label}v.get(i)}}"')
        lines.append("    }")
        exp += [f"{label} {x}" for x in py]
    lines.append('    beam f"subset {set_is_subset(sa, sa)} {set_equals(sa, sb)}"')
    exp.append("subset true false")

    # dedup (result order unspecified -> sorted before printing)
    lines.append("    atom dd = vec_sorted(vec_dedup(words))")
    lines.append("    for i in 0..dd.len() {")
    lines.append('        beam f"dedup {dd.get(i)}"')
    lines.append("    }")
    exp += [f"dedup {w}" for w in sorted(set(WORDS))]

    # vec helpers
    lines.append('    atom pc = vec_count(words, "pear")')
    lines.append('    beam f"count pear {pc}"')
    exp.append(f"count pear {WORDS.count('pear')}")
    lines.append('    show("idx fig", vec_index_of(words, "fig"))')
    exp.append(f"idx fig some {WORDS.index('fig')}")
    lines.append('    show("idx ghost", vec_index_of(words, "ghost"))')
    exp.append("idx ghost none")
    lines.append("    atom rev = vec_reversed(temps)")
    lines.append('    beam f"rev {rev.get(0)} {rev.get(rev.len() - 1)}"')
    exp.append(f"rev {TEMPS[-1]} {TEMPS[0]}")
    lines.append('    show("tmin", vec_min_int(temps))')
    exp.append(f"tmin some {min(TEMPS)}")
    lines.append('    show("tmax", vec_max_int(temps))')
    exp.append(f"tmax some {max(TEMPS)}")
    lines.append("}")
    return lines, exp


def gen_map_set():
    lines, exp = [], []
    lines.append('~link "collections"')
    lines.append('')
    lines.append('pulse show(label: str, o: Option<int>) {')
    lines.append('    probe o {')
    lines.append('        diverge Option.Some(v) -> beam f"{label} some {v}"')
    lines.append('        diverge Option.None -> beam f"{label} none"')
    lines.append('    }')
    lines.append('}')
    lines.append('')
    lines.append('pulse main() {')

    # str-keyed map: insert / overwrite / lookup / remove / clear
    lines.append("    atom m: Map<str, int> = spawn Map<str, int> { }")
    lines.append('    beam f"empty {m.is_empty()} {m.len()}"')
    exp.append("empty true 0")
    lines.append('    m.set("a", 1)')
    lines.append('    m.set("b", 2)')
    lines.append('    m.set("a", 10)')
    lines.append('    atom ga = m.get("a")')
    lines.append('    atom hb = m.has("b")')
    lines.append('    atom hz = m.has("z")')
    lines.append('    beam f"len {m.len()} a {ga} has_b {hb} has_z {hz}"')
    exp.append("len 2 a 10 has_b true has_z false")
    lines.append('    atom gor = m.get_or("z", 99)')
    lines.append('    beam f"get_or {gor}"')
    exp.append("get_or 99")
    lines.append('    show("get z", map_get(m, "z"))')
    exp.append("get z none")
    lines.append('    atom rma = m.remove("a")')
    lines.append('    atom rma2 = m.remove("a")')
    lines.append('    beam f"rm a {rma} rm a2 {rma2} len {m.len()}"')
    exp.append("rm a 1 rm a2 0 len 1")
    lines.append("    m.clear()")
    lines.append('    beam f"after clear {m.is_empty()} {m.len()}"')
    exp.append("after clear true 0")

    # int-keyed map
    lines.append("    atom im: Map<int, str> = spawn Map<int, str> { }")
    lines.append('    im.set(7, "seven")')
    lines.append('    im.set(3, "three")')
    lines.append('    beam f"im {im.get(7)} {im.get(3)} {im.len()}"')
    exp.append("im seven three 2")
    lines.append("    atom iks = im.keys()")
    lines.append("    atom ivals = im.values()")
    lines.append('    beam f"pairing {iks.len()} {ivals.len()}"')
    exp.append("pairing 2 2")

    # set: add duplicate, remove, clear
    lines.append("    atom s: Set<int> = spawn Set<int> { }")
    lines.append('    beam f"add {s.add(5)} {s.add(5)} {s.add(9)} len {s.len()}"')
    exp.append("add true false true len 2")
    lines.append('    beam f"has {s.has(5)} rm {s.remove(5)} rm2 {s.remove(5)} len {s.len()}"')
    exp.append("has true rm 1 rm2 0 len 1")
    lines.append("    s.clear()")
    lines.append('    beam f"s empty {s.is_empty()}"')
    exp.append("s empty true")

    # vec: set / remove_at / pop / clear
    lines.append("    atom v: Vec<int> = spawn Vec<int> { }")
    for x in (10, 20, 30, 40):
        lines.append(f"    v.push({x})")
    lines.append('    beam f"vset {v.set(1, 25)} get {v.get(1)}"')
    exp.append("vset 25 get 25")
    lines.append('    beam f"rmat {v.remove_at(0)} len {v.len()} first {v.get(0)}"')
    exp.append("rmat 10 len 3 first 25")
    lines.append('    beam f"pop {v.pop()} len {v.len()}"')
    exp.append("pop 40 len 2")
    lines.append("    v.clear()")
    lines.append('    beam f"v empty {v.is_empty()} {v.len()}"')
    exp.append("v empty true 0")
    lines.append("}")
    return lines, exp


def main():
    for name, gen in [("collections_typed", gen_typed),
                      ("collections_map_set", gen_map_set)]:
        lines, exp = gen()
        with open(os.path.join(OUT, name + ".xp"), "w") as fh:
            fh.write("\n".join(lines) + "\n")
        with open(os.path.join(OUT, name + ".expected"), "w") as fh:
            fh.write("\n".join(exp) + "\n")
        print(f"{name}: {len(exp)} expected lines")


if __name__ == "__main__":
    main()
