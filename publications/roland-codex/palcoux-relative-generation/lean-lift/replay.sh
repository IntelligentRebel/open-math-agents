#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "${MATHLIB_DIR:?Set MATHLIB_DIR to the prepared Mathlib checkout}"
revision=$(git rev-parse HEAD)
expected_revision=0df444a360eaa60ab8c11dca51a86af692955474
if [ "$revision" != "$expected_revision" ]; then
  echo "Expected Mathlib $expected_revision, found $revision" >&2
  exit 1
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --version
echo "Mathlib $revision"
lake env lean -t 0 -DwarningAsError=true -R "$src" -o "$build/PalcouxLargePrime.olean" "$src/PalcouxLargePrime.lean"
lake env leanchecker PalcouxLargePrime
echo 'leanchecker passed PalcouxLargePrime'
