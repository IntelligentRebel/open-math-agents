#!/bin/sh
# Compile with kernel trust level zero, print each theorem's axioms, and replay its module.
set -eu
if [ "$#" -ne 1 ]; then
    echo "Usage: $0 /path/to/pinned-mathlib4-checkout" >&2
    exit 2
fi
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
mathlib=$(CDPATH='' cd -- "$1" && pwd)
expected=0df444a360eaa60ab8c11dca51a86af692955474
cd "$mathlib"
actual=$(git rev-parse HEAD)
if [ "$actual" != "$expected" ]; then
    echo "Mathlib revision $expected is required; found $actual." >&2
    exit 2
fi
lean_version=$(lake env lean --version)
case "$lean_version" in
    'Lean (version 4.33.1,'*) ;;
    *) echo "Lean 4.33.1 required; found $lean_version" >&2; exit 2 ;;
esac
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
echo "$lean_version"
echo "Mathlib $actual"
lake env lean -t 0 -DwarningAsError=true -R "$src" -o "$build/SunAlgebra.olean" "$src/SunAlgebra.lean"
lake env leanchecker SunAlgebra
echo 'SunAlgebra passed leanchecker.'
