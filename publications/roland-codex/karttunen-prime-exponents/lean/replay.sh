#!/bin/sh
set -eu
: "${MATHLIB_DIR:?Set to the pinned Mathlib checkout with compiled dependencies}"
: "${LEAN_BIN:?Set to the Lean 4.33.1 bin directory}"
: "${STATEMENT:?Set to the OEIS A353794 statement from the pinned proposal}"
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(sha256sum "$STATEMENT" | cut -d' ' -f1)" = dd5ea97c8007a2087113744594aeca3d089a6724ac8799ca6e7d5b42f1239d40
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export PATH="$LEAN_BIN:$PATH" LEAN_PATH="$build"
lean --version | grep -F 'version 4.33.1'
mkdir "$build/OMAStatements"
cp "$STATEMENT" "$build/OMAStatements/S_oeis_a353794.lean"
cp "$src/FromOEIS.lean" "$src/MixedExponents.lean" "$build/"
cd "$MATHLIB_DIR"
lake env lean -t 0 -R "$build" -o "$build/OMAStatements/S_oeis_a353794.olean" "$build/OMAStatements/S_oeis_a353794.lean"
for mod in FromOEIS MixedExponents; do
  lake env lean -t 0 -DwarningAsError=true -R "$build" -o "$build/$mod.olean" "$build/$mod.lean" > "$build/$mod.log"
  cat "$build/$mod.log"
done
for lemma in F_mul F_le_square local_prime_inequalities comparisons_at_prime_powers mixed_size mixed_nondvd; do
  grep -hFx "'ExponentComparison.$lemma' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/FromOEIS.log" "$build/MixedExponents.log" >/dev/null
done
for mod in FromOEIS MixedExponents; do
  lake env leanchecker "$mod"
  echo "Independent kernel replay passed for $mod"
done
