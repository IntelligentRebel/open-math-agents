#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$src"/*.py "$tmp"
cd "$tmp"
python3 exchange.py > exchange.txt
diff -u "$src/expected/exchange.txt" exchange.txt
python3 finite.py > finite.txt
diff -u "$src/expected/finite.json" finite.json
python3 squarefree.py > squarefree.txt
diff -u "$src/expected/squarefree.txt" squarefree.txt
python3 independent_partitions.py > independent_partitions.json
diff -u "$src/expected/independent_partitions.json" independent_partitions.json
g++ -O2 -std=c++17 "$src/check_middle.cpp" -lgmpxx -lgmp -o check-middle
./check-middle > check-middle.txt
diff -u "$src/expected/check-middle.txt" check-middle.txt
echo "All five calculations match the supplied outputs."
