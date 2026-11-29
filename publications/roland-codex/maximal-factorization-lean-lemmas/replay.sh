#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
: "${MATHLIB_DIR:?Set MATHLIB_DIR to the pinned, built Mathlib checkout}"
: "${LEAN_BIN:?Set LEAN_BIN to the Lean 4.33.1 bin directory}"
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export PATH="$LEAN_BIN:$PATH"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
cp "$src/FactorizationTransfer.lean" "$src/PrimitiveDegree.lean" "$src/PerfectFourActions.lean" "$build/"
cd "$MATHLIB_DIR"
lean --version
for mod in FactorizationTransfer PrimitiveDegree PerfectFourActions; do
  lake env lean -t 0 -DwarningAsError=true -R "$build" -o "$build/$mod.olean" "$build/$mod.lean"
  lake env leanchecker "$mod"
  printf 'Kernel replay passed %s.\n' "$mod"
done
