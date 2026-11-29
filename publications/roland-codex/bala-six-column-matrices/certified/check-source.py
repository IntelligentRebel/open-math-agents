"""Check the accepted declaration source and its exact prefix using pinned SHA-256."""
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
MODULE = HERE / 'OMAStatements' / 'S_oeis_a172572.lean'
PIN = '3cc0adc5ab229bb07365a8f216b4b9071cf0462c6dfc07c8942ae5103b5e2fa6'
PREFIX_PIN = 'ddfc197a4c4ee2913d1edc6865d3377651da17c0ed45d27d51ca0b233e81806e'
PREFIX_LENGTH = 1221
END = b'end OMA.S_oeis_a172572\n'

def check(source=None):
    module = MODULE.read_bytes()
    prefix = module[:PREFIX_LENGTH]
    assert sha256(prefix).hexdigest() == PREFIX_PIN
    assert module == prefix + END
    if source is not None:
        upstream = Path(source).read_bytes()
        assert sha256(upstream).hexdigest() == PIN
        assert upstream.startswith(prefix)
        assert upstream[PREFIX_LENGTH:].startswith(b"/-- The conjectured recurrence and Bala's congruences. -/")
    print('Verified accepted definition prefix (1221 bytes).')

if __name__ == '__main__':
    if len(sys.argv) > 2:
        raise SystemExit('usage: python3 check-source.py [upstream-file.lean]')
    check(*sys.argv[1:])
