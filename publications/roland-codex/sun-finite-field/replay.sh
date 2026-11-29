#!/bin/sh
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo "Usage: sh replay.sh MATHLIB_CHECKOUT [PATH_TO_SunAlgebra.lean]" >&2
  exit 2
fi
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
mathlib=$(CDPATH='' cd -- "$1" && pwd)
dependency=$(realpath "${2:-$src/../sun-hankel/SunAlgebra.lean}")
expected_mathlib=0df444a360eaa60ab8c11dca51a86af692955474
expected_base=d054b541eb7fc3a0107c68c22bd49474225def7313f8e3a115d8fe017d6d4f23
actual_mathlib=$(git -C "$mathlib" rev-parse HEAD)
if [ "$actual_mathlib" != "$expected_mathlib" ]; then
  echo "Mathlib revision differs from $expected_mathlib" >&2
  exit 2
fi
if [ "$(sha256sum "$dependency" | cut -d ' ' -f 1)" != "$expected_base" ]; then
  echo "SunAlgebra.lean differs from the published dependency" >&2
  exit 2
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
cd "$mathlib"
lake env lean --version
echo "Mathlib $actual_mathlib"
if ! lake env lean -t 0 -DwarningAsError=true -R "$(dirname "$dependency")" -o "$build/SunAlgebra.olean" "$dependency" > "$build/base.log" 2>&1; then
  cat "$build/base.log" >&2
  exit 1
fi
lake env leanchecker SunAlgebra
for module in CentralQuadratic TruncatedMoments; do
  lake env lean -t 0 -DwarningAsError=true -R "$src" -o "$build/$module.olean" "$src/$module.lean"
  lake env leanchecker "$module"
  echo "$module passed leanchecker."
done
