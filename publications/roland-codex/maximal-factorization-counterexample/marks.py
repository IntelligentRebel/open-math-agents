"""Verify six decompositions of PSU(4,3) coset products from pinned tomlib data."""
import hashlib
import json
from pathlib import Path

def read_arrays(raw):
    # tmunit.tom uses five comma-separated JSON-compatible integer arrays
    # (or zero for omitted marks) after the selected LIBTOM name.
    import re
    match = re.search(r'LIBTOM\(\s*"U4\(3\)"\s*,\s*', raw)
    if match is None:
        raise ValueError("Cannot find U4(3)")
    offset = match.end()
    result = []
    for _ in range(5):
        entry, offset = json.JSONDecoder().raw_decode(raw, offset)
        result.append(entry)
        offset += re.match(r"\s*,\s*", raw[offset:]).end()
    return result


def main():
    base = Path(__file__).resolve().parent
    raw = (base / "atlas-data" / "tmunit.tom").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == (
        "52c275c97f34e9f535ac613970aedcc272f9bf936b59a5b78211ba1dbe761642"
    )
    data = raw.decode("latin1")
    subs, explicit, counts, orders, normalizer = read_arrays(data)
    assert explicit == 0
    assert len(orders) == 381 and orders[-1] == 3265920
    chosen = (374, 380, 375, 376)
    assert all(not any(k in row[:-1] for row in subs[:-1]) for k in chosen)
    assert [orders[k-1] for k in chosen] == [6048, 29160, 11664, 20160]
    rows = {}
    for k, (support, subcounts) in enumerate(zip(subs, counts, strict=True), 1):
        assert support[-1] == k
        rows[k] = {}
        for j, count in zip(support, subcounts, strict=True):
            value, rem = divmod(count * orders[normalizer[j-1]-1], orders[k-1])
            assert rem == 0 and value > 0
            rows[k][j] = value
    results = []
    for a, b in ((374,380), (375,376), (374,375), (374,376), (380,375), (380,376)):
        product = {j: rows[a][j]*rows[b][j] for j in rows[a].keys() & rows[b].keys()}
        parts = []
        while product:
            k = max(product)
            copies, rem = divmod(product[k], rows[k][k])
            assert rem == 0 and copies > 0
            for j, mark in rows[k].items():
                product[j] -= copies*mark
                assert product[j] >= 0
            product = {j:v for j,v in product.items() if v}
            parts.append([k, copies, orders[k-1], orders[-1]//orders[k-1]])
        results.append([a, b, parts])
    assert results == json.loads((base / "U43-six-products.json").read_text())
    assert [sum(p[1] for p in result[2]) for result in results] == [1,1,2,2,2,2]
    print("PASS: four maximal classes of distinct orders; orbit counts 1,1,2,2,2,2.")


if __name__ == "__main__":
    main()
