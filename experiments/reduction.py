"""Independent small check for the bounded-length investigation.

This version deliberately omits the inexpensive rank filter in holes.cpp.
It tests all multisets with entries <= 3*n and uses Python integers.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations
import sys

from check import moves, spectrum


@cache
def smallest(w):
    if w[0] == 1:
        return 1
    result = w[0]
    for _, v in moves(w):
        result = min(result, smallest(tuple(sorted(v))))
        if result == 1:
            break
    return result


def test(n):
    fib = [0, 1, 2]
    while len(fib) <= 4*n + 8:
        fib.append(fib[-1]+fib[-2])
    buckets = defaultdict(list)
    for a in combinations_with_replacement(range(1, 3*n+1), n):
        value = 0
        for k in range(n):
            if smallest(a[k:]) > bisect_right(fib, value):
                break
            value += fib[a[k]]
        else:
            buckets[value].append(a)
    smallest.cache_clear()
    counts = Counter()
    max_length = terms = 0
    for _, group in sorted(buckets.items()):
        terms += len(group)
        for a in group:
            for w in set(permutations(a)):
                bits = spectrum(w)
                last = bits.bit_length()-1
                first = (bits & -bits).bit_length()-1
                h = last - first + 1 - bits.bit_count()
                assert h <= max(0, n-2), (w, h)
                counts[h] += 1
                max_length = max(max_length, last)
        spectrum.cache_clear()
    print(f"n={n}: {terms} multisets, {sum(counts.values())} words, "
          f"max length {max_length}, holes {dict(sorted(counts.items()))}", flush=True)


if __name__ == "__main__":
    for size in range(1, 1 + (int(sys.argv[1]) if len(sys.argv)>1 else 6)):
        test(size)
