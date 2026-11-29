"""Check the four integer-set inclusions in the even interior-chord proof.

Uses Python 3 and the system libisl C library. No sampling or search for
witnesses is required. Site indices are those of the table in the paper.
"""
from ctypes import CDLL, c_char_p, c_int, c_void_p
from ctypes.util import find_library
from itertools import product


PAIRS = {
    (0, 0): [(0, 3), (15, 16), (3, 4)],
    (0, 1): [(0, 3), (12, 15), (7, 8), (0, 12), (0, 16), (2, 4), (3, 16)],
    (1, 0): [(15, 16), (3, 4), (8, 11), (0, 12), (0, 15), (0, 16), (2, 4)],
    (1, 1): [(3, 4), (12, 15), (0, 3), (0, 4)],
}


def distance(p, r, x, y, k):
    return min(abs(p-x) + abs(r-y),
               abs(p) + r + 1 + abs(k-x) + y,
               abs(p-k) + r + 1 + abs(x) + y)


def check_small(k):
    vertices = list(product(range(-1, k+2), range(2)))
    profiles = [[distance(p, r, x, y, k) for x, y in vertices]
                for p, r in vertices]
    maximum = max(len(set(zip(a, b))) for a, b in product(profiles, repeat=2))
    print(f"k={k}: at most {maximum} signatures on {len(vertices)} vertices")
    if maximum >= len(vertices):
        raise RuntimeError(f"Found a resolving pair for k={k}")


COLUMNS = ("-1", "0", "1", "h-1", "h", "h+1", "2h-1", "2h", "2h+1")


def abs_difference(a, b):
    return f"max(({a})-({b}),({b})-({a}))"


def symbolic(p, r, site):
    x, y = COLUMNS[site//2], site%2
    direct = abs_difference(p, x) + f"+{abs(r-y)}"
    forward = abs_difference(p, "0") + f"+{r+1+y}+" + abs_difference("2h", x)
    reverse = abs_difference(p, "2h") + f"+{r+1+y}+" + abs_difference("0", x)
    return f"min({direct},{forward},{reverse})"


def check_unbounded():
    name = find_library("isl")
    if name is None:
        raise RuntimeError("Install libisl, including its shared library")
    lib = CDLL(name)

    def bind(name, result, *arguments):
        function = getattr(lib, "isl_" + name)
        function.restype, function.argtypes = result, arguments
        return function

    ctx = bind("ctx_alloc", c_void_p)()
    read = bind("set_read_from_str", c_void_p, c_void_p, c_char_p)
    difference = bind("set_subtract", c_void_p, c_void_p, c_void_p)
    coalesce = bind("set_coalesce", c_void_p, c_void_p)
    is_empty = bind("set_is_empty", c_int, c_void_p)
    free = bind("set_free", c_void_p, c_void_p)

    def region(conditions):
        s = read(ctx, f"{{ [h,p,q] : {conditions} }}".encode())
        if not s:
            raise RuntimeError("Invalid integer-set expression")
        return s

    domain = "h >= 5 and -1 <= p <= q <= 2h+1"
    for (r, u), pairs in PAIRS.items():
        remaining = region(domain)
        for i, j in pairs:
            first = f"{symbolic('p',r,i)}={symbolic('p',r,j)}"
            second = f"{symbolic('q',u,i)}={symbolic('q',u,j)}"
            collisions = region(f"{domain} and {first} and {second}")
            remaining = coalesce(difference(remaining, collisions))
            if not remaining:
                raise RuntimeError("Integer-set operation failed")
        if is_empty(remaining) != 1:
            raise RuntimeError(f"Uncovered landmark parameters for rows {r},{u}")
        free(remaining)
        print(f"rows {r},{u}: complement of {len(pairs)} collision regions is empty")
    bind("ctx_free", None, c_void_p)(ctx)


if __name__ == "__main__":
    for k in (4, 6, 8):
        check_small(k)
    check_unbounded()
