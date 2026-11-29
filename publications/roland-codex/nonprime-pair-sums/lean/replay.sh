#!/bin/sh
set -eu
: "${MATHLIB_DIR:?Set MATHLIB_DIR to the pinned Mathlib checkout with compiled dependencies}"
: "${LEAN_BIN:?Set LEAN_BIN to the Lean 4.33.1 bin directory}"
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
staging=$(mktemp -d)
trap 'rm -rf "$staging"' EXIT
cp "$src"/OppositePairs.lean "$src"/ResidueSurplus.lean "$src"/NaturalPairs.lean "$staging/"
export PATH="$LEAN_BIN:$PATH"
export LEAN_PATH="$staging"
cd "$MATHLIB_DIR"
lean --version
for module in OppositePairs ResidueSurplus NaturalPairs; do
  lake env lean -t 0 -DwarningAsError=true -R "$staging" -o "$staging/$module.olean" "$staging/$module.lean"
  lake env leanchecker "$module"
  printf 'Kernel replay passed %s.\n' "$module"
done
