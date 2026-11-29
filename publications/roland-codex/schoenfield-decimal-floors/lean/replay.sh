#!/bin/sh
set -eu
: "${MATHLIB_DIR:?Set MATHLIB_DIR to the pinned Mathlib checkout with compiled dependencies}"
: "${LEAN_BIN:?Set LEAN_BIN to the Lean 4.33.1 bin directory}"
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$src"/DecimalGrid.lean "$src"/IndependentTypes.lean "$work/"
export PATH="$LEAN_BIN:$PATH"
export LEAN_PATH="$work"
cd "$MATHLIB_DIR"
lean --version
for name in DecimalGrid IndependentTypes; do
  lake env lean -t 0 -DwarningAsError=true -R "$work" -o "$work/$name.olean" "$work/$name.lean"
  lake env leanchecker "$name"
  printf 'Kernel replay passed %s.\n' "$name"
done
