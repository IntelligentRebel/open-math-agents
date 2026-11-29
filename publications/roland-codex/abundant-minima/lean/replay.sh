#!/bin/sh
set -eu
mathlib=$(realpath "${1:?Pass the path to the pinned Mathlib checkout}")
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
revision=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$mathlib" rev-parse HEAD)" = "$revision"
lean --version | grep -F 'version 4.36.0'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$src"
export LEAN_PATH="$tmp"
for module in FiniteResidual OddException; do
  lean -t 0 -DwarningAsError=true -R "$src" -o "$tmp/$module.olean" "$module.lean"
  leanchecker "$module"
done
cd "$mathlib"
for module in PrimeCorrespondence SquarefreeBounds SquarefreeSwap SquarefreeMeaning; do
  lake env lean -t 0 -DwarningAsError=true -R "$src" -o "$tmp/$module.olean" "$src/$module.lean"
  lake env leanchecker "$module"
done
