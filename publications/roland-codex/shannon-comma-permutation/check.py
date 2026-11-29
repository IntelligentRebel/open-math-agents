"""Recompute Shannon's fixed points and check against an optional OEIS b-file."""
from pathlib import Path
import sys


def sequence(count):
    terms=[1,2]
    used={1,2}
    cursor={}
    while len(terms)<count:
        h=int(str(terms[-1])[0])
        word=str(10*(terms[-2]%10)+h)
        x=cursor.get(word,1)
        while x in used or word not in str(x):
            x+=1
        cursor[word]=x+1
        terms.append(x)
        used.add(x)
    return terms[:count]


terms=sequence(10000)
fixed=[n for n,a in enumerate(terms[:7052],1) if n==a]
assert fixed==[1,2,10,11,2863,3164,3545,3947,6835,6947,7052]
assert 10000*99**1000<=100**1000
if len(sys.argv)>1:
    pairs=[tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()
           if line.strip() and not line.strip().startswith('#')]
    assert pairs==list(enumerate(terms,1))
print('First',len(terms),'terms computed; fixed indices through 7052:',*fixed)
