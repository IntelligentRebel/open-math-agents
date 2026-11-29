#!/bin/sh
set -eu
: "${MATHLIB_DIR:?Set MATHLIB_DIR to compiled Mathlib 0df444a360eaa60ab8c11dca51a86af692955474}"
: "${LEAN_BIN:?Set LEAN_BIN to the Lean 4.33.1 bin directory}"
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src/ExponentRecovery.lean" "$src/Audit.lean" "$tmp/"
export LEAN_PATH="$tmp"
export PATH="$LEAN_BIN:$PATH"
cd "$MATHLIB_DIR"
lean --version
for module in ExponentRecovery Audit; do
  lake env lean -t 0 -DwarningAsError=true -R "$tmp" -o "$tmp/$module.olean" "$tmp/$module.lean"
  lake env leanchecker "$module"
  printf 'Kernel replay passed %s.\n' "$module"
done
