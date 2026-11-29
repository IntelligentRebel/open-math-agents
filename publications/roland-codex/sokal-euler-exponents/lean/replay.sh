#!/bin/sh
set -eu
: "${MATHLIB_DIR:?Set to the pinned Mathlib checkout with compiled dependencies}"
: "${LEAN_BIN:?Set to the Lean 4.33.1 bin directory}"
: "${STATEMENT:?Set to the upstream statements/oeis-a206000.lean}"
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(sha256sum "$STATEMENT" | cut -d' ' -f1)" = c53eaeaa3b19ad092a1d1c58e33567f50317a39eb85a3b417b7e9675720ea3df
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export PATH="$LEAN_BIN:$PATH" LEAN_PATH="$build"
lean --version | grep -F 'version 4.33.1'
mkdir "$build/OMAStatements"
cp "$STATEMENT" "$build/OMAStatements/S_oeis_a206000.lean"
cp "$src/EulerBridge.lean" "$src/TypeAudit.lean" "$build/"
cd "$MATHLIB_DIR"
lake env lean -t 0 -R "$build" -o "$build/OMAStatements/S_oeis_a206000.olean" "$build/OMAStatements/S_oeis_a206000.lean"
for mod in EulerBridge TypeAudit; do
  lake env lean -t 0 -DwarningAsError=true -R "$build" -o "$build/$mod.olean" "$build/$mod.lean"
done
lake env leanchecker EulerBridge TypeAudit
