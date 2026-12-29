"""Independent checks with positive paper indices and labelled moves.

Run with Python 3.10+ from any directory. No Lean output or precalculated
state graph is read. All coefficients are arbitrary-precision integers.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import comb


def moves(w):
    """Yield (zero-based position, successor) once for each legal position."""
    for p, (x, y) in enumerate(zip(w, w[1:])):
        if x > y:
            r = y, x
        elif x + 1 == y:
            r = (x + 2,)
        elif x == y == 1:
            r = (2,)
        elif x == y == 2:
            r = 1, 3
        elif x == y:
            r = x - 2, x + 1
        else:
            continue
        yield p, w[:p] + r + w[p + 2:]


def distances(w, depth):
    d = {w: 0}
    frontier = {w}
    for k in range(1, depth + 1):
        frontier = {v for s in frontier for _, v in moves(s)} - d.keys()
        d.update(dict.fromkeys(frontier, k))
    return d


def triples(N):
    radii = Counter()
    for w in product(range(1, N + 1), repeat=3):
        edges = list(moves(w))
        if len(edges) != 2:
            continue
        l, r = [distances(v, 2) for _, v in edges]
        meet = l.keys() & r.keys()
        assert meet, w
        radii[1 + min(max(l[v], r[v]) for v in meet)] += 1
    print(f"Triples through {N}: {sum(radii.values())} competing pairs")
    print("Smallest maximum branch length:", sorted(radii.items()))
    return sum(radii.values())


def initial(m):
    return tuple(range(2, 2*m+1, 2)) + (max(1, 2*m), 2*m+1)


def state(m, i, j):
    left = list(range(2, 2*i+1, 2)) + [max(1, 2*i)]
    mid = list(range(2*i+3, 2*j+2, 2)) + [2*j+1]
    return tuple(left + mid + list(range(2*j+4, 2*m+3, 2)))


def check_triangle(m):
    coords = {(i, j): state(m, i, j) for j in range(m+1) for i in range(j+1)}
    last = tuple(range(2, 2*m+3, 2))
    assert len(set(coords.values())) == len(coords)
    assert not list(moves(last))
    assert coords[m, m] == initial(m)
    for (i, j), w in coords.items():
        expected = []
        if i:
            expected.append((i-1, coords[i-1, j]))
        if i < j:
            expected.append((j, coords[i, j-1]))
        else:
            expected.append((i, last))
        assert list(moves(w)) == expected, (i, j, w)

    @cache
    def polynomial(w):
        children = list(moves(w))
        if not children:
            return Counter({0: 1})
        out = Counter()
        for _, v in children:
            for k, a in polynomial(v).items():
                out[k+1] += a
        return out

    poly = polynomial(initial(m))
    assert polynomial.cache_info().currsize == len(coords) + 1
    assert poly == {2*d+1: comb(2*d, d)//(d+1) for d in range(m+1)}
    for (i, j), w in coords.items():
        h = j-i
        expected = {2*d+h+1: comb(2*d+h, d)-comb(2*d+h, d+h+1) for d in range(i+1)}
        assert polynomial(w) == expected, (m, i, j)
    polynomial.cache_clear()
    return poly


@cache
def spectrum(w):
    """Bit n is set exactly when n is an attainable length."""
    result = 0
    for _, v in moves(w):
        result |= spectrum(v) << 1
    return result or 1


def lengths(bits):
    return [i for i in range(bits.bit_length()) if (bits >> i) & 1]


def main():
    assert triples(35) == 9061
    for m in range(41):
        poly = check_triangle(m)
        if m in (0, 1, 2, 3, 4, 40):
            print(f"m={m}: {len(poly)} lengths, {sum(poly.values())} plays, "
                  f"leading coefficient {poly[2*m+1]}")
    print("All positions, states, Catalan and ballot coefficients agree for 0 <= m <= 40.")
    for n in range(19):
        L = lengths(spectrum((1,)*n))
        assert L == list(range(min(L), max(L)+1))
        print(f"n={n}: [{min(L)}, {max(L)}]")
    w = (2, 4, 6, 8, 7, 8)
    assert lengths(spectrum(w)) == [2, 4, 5, 7, 9, 11]
    for path in [(2, 1, 3, 2, 1), (2, 3, 1, 2, 1)]:
        w = initial(3)
        for p in path:
            w = dict(moves(w))[p]
        assert w == (2, 4, 6, 8)
    print("Both paths in Figure 1 and the four-hole example agree.")
    from play import last_fork
    for m in range(1, 41):
        positions = [last_fork(initial(m), 2*d)[2] for d in range(1, m+1)]
        assert positions == list(reversed(range(m)))
    print("All 820 holes for 1 <= m <= 40 give the predicted fork positions.")
    print("All checks passed.")


if __name__ == "__main__":
    main()
