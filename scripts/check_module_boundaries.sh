#!/usr/bin/env bash
# Module boundary check (structural refactor, 2026-12-22).
#
# Rules enforced over compiler/:
#   1. No relative ../ includes — a module reaches another
#      module's header by plain name, through the include path
#      its CMake target_link_libraries declaration grants.
#   2. A module may include another module's public header only
#      if that dependency is declared in the table below (which
#      mirrors CMakeLists.txt target_link_libraries PRIVATE).
#      Foundation headers (xphage/*.hpp under include/) and a
#      module's own headers are always allowed.
#   3. No compiler .cpp/.hpp file over 3000 lines (god-file cap).
#
# Keep the table and CMakeLists.txt in sync; this script is the
# CI gate that makes the walls real rather than conventional.
set -u
cd "$(dirname "$0")/.."
fail=0

# module -> allowed cross-module header owners
declare -A ALLOWED=(
  [xphage_ast]=""
  [xphage_lexer]=""
  [xphage_parse]="xphage_lexer"
  [xphage_sema]=""
  [xphage_generics]=""
  [xphage_middle]="xphage_lexer xphage_parse"
  [xphage_codegen_transpiler]="xphage_lexer xphage_parse"
  [xphage_codegen_llvm]="xphage_lexer xphage_parse"
  [xphage_codegen_lysogen]="xphage_lysogen"
  [xphage_lysogen]=""
  [xphage_linker]=""
  [xphage_interface]="xphage_ast xphage_lexer xphage_parse xphage_middle xphage_sema xphage_generics xphage_codegen_transpiler xphage_codegen_llvm xphage_codegen_lysogen xphage_lysogen xphage_linker"
  [xphage_driver]="xphage_interface xphage_linker xphage_codegen_llvm xphage_lysogen xphage_sema"
)

# header basename -> owning module
declare -A OWNER=()
for h in compiler/*/include/*.hpp; do
  mod=$(echo "$h" | cut -d/ -f2)
  OWNER[$(basename "$h")]="$mod"
done

for f in $(find compiler -name '*.cpp' -o -name '*.hpp'); do
  mod=$(echo "$f" | cut -d/ -f2)
  lines=$(wc -l < "$f")
  if [ "$lines" -gt 3000 ]; then
    echo "BOUNDARY: $f has $lines lines (cap 3000)"
    fail=1
  fi
  while IFS= read -r inc; do
    case "$inc" in
      ../*|../../*)
        echo "BOUNDARY: $f relative include \"$inc\""
        fail=1 ;;
      xphage/*) ;;  # foundation
      *.hpp)
        owner="${OWNER[$inc]:-}"
        if [ -n "$owner" ] && [ "$owner" != "$mod" ]; then
          case " ${ALLOWED[$mod]:-} " in
            *" $owner "*) ;;
            *) echo "BOUNDARY: $f includes $inc ($owner) without declared dependency"
               fail=1 ;;
          esac
        fi ;;
    esac
  done <<EOF
$(grep -oE '^[[:space:]]*#include[[:space:]]*"[^"]+"' "$f" | sed -E 's/.*"([^"]+)"/\1/')
EOF
done

if [ "$fail" -ne 0 ]; then
  echo "module boundary check FAILED"
  exit 1
fi
echo "module boundary check OK"
