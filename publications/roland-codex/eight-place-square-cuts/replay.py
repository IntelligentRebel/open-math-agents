"""Recompute and compare both exact enumerations for total cut spacing 2 through 8."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
counts = {}
for name, arguments in [('forward', ['8']), ('reverse', [])]:
    output = subprocess.check_output([sys.executable, str(root / (name + '.py')), *arguments], text=True)
    observed = [json.loads(line) for line in output.splitlines()]
    expected = [json.loads(line) for line in (root / (name + '-expected.jsonl')).read_text().splitlines()]
    if observed != expected or [row['g'] for row in observed] != list(range(2, 9)):
        raise SystemExit(f'{name} disagrees with its published results')
    counts[name] = [(row['stats']['prefixes'], row['stats']['third_squares_tested' if name == 'forward' else 'inner_squares']) for row in observed]
    witness_field = 'witnesses' if name == 'forward' else 'all_three'
    if any(row[witness_field] for row in observed):
        raise SystemExit(f'{name} found a three-cut witness')
    print(f'{name} reproduced all seven rows', flush=True)
if counts['forward'] != counts['reverse']:
    raise SystemExit('Independent counts of candidate prefixes or inner square pairs disagree')
print('Exact certificate verified for outer cut spacing at most 8.')
