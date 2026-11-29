"""Retrieve the ATLAS permutation files and the pinned GAP table, checking every hash."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

base = Path(__file__).resolve().parent / 'atlas-data'
base.mkdir(exist_ok=True)
atlas = 'https://brauer.maths.qmul.ac.uk/Atlas/clas/U43/mtx/U43D8G1-p'
pins = {'p112.1': '478f172f2dacadbe371273aea657d4381427a68ff0d3e795cc585d63f6165140',
 'p112.2': '78e81fe02e6055b9c46bdd1c2f42484c7dc516bb58f57649ec51b8a1299c334d',
 'p280.1': '4f9cdc0df1993860ecb61342d9cf3ce02614521a0834d3a669bb2bb3902b6da8',
 'p280.2': 'b81ccadd180ea6f3df408a5033ca087e17cbf603416027f4d76b94f6a73e7259',
 'p324.1': '00dc02f7b9ffbeb62132b5af6b551a0eee2406e2c41f4e6af15d927c9f64b140',
 'p324.2': 'f7be3ea60489b3ef8e8393089da05626a5080a4583aad4f02af12727f5e7d798',
 'p540.1': '846cc933acb602947b9c85510ef736f1d392c5747be1ce287878a37bcd1187a8',
 'p540.2': '4d1e6d7f97666fad90f33f989d398bba54fa433093db3be1a9dbee313c8a78e4'}
items = []
for name, expected in sorted(pins.items()):
    degree, number = name[1:].split('.')
    items.append((name, atlas + degree + 'B0.m' + number, expected))
items.append(('tmunit.tom', 'https://raw.githubusercontent.com/gap-packages/tomlib/b47e974088d0a351fe0c15f37af0aa3ee4af5751/data/tmunit.tom', '52c275c97f34e9f535ac613970aedcc272f9bf936b59a5b78211ba1dbe761642'))
for name, url, expected in items:
    path = base / name
    data = path.read_bytes() if path.exists() else urlopen(url, timeout=60).read()
    if sha256(data).hexdigest() != expected:
        raise SystemExit('Digest mismatch for ' + name)
    if not path.exists():
        path.write_bytes(data)
    print(name, expected)
