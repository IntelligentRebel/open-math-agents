#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
: "${MATHLIB_DIR:?Set MATHLIB_DIR to the pinned Mathlib checkout with its compiled library}"
: "${LEAN_BIN:?Set LEAN_BIN to the Lean 4.33.1 bin directory}"
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export PATH="$LEAN_BIN:$PATH"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
cp "$src/DecimalSuffix.lean" "$build/DecimalSuffix.lean"
cd "$MATHLIB_DIR"
lean --version
lake env lean -t 0 -DwarningAsError=true -R "$build" -o "$build/DecimalSuffix.olean" "$build/DecimalSuffix.lean"
lake env leanchecker DecimalSuffix
echo 'Kernel replay passed DecimalSuffix.'
