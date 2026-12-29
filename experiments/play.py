"""Explore one ordered word, including a last-fork witness for each hole.

Example: python experiments/play.py 2 4 6 8 7 8 --length 9 --hole 10
Counts position lists by dynamic programming. The reachable graph may be large.
"""
import argparse
from collections import Counter
from functools import cache
from check import moves


@cache
def counts(w):
    ans = Counter()
    for _, child in moves(w):
        for k, value in counts(child).items():
            ans[k+1] += value
    return ans or Counter({0: 1})


def realize(w, length):
    if length not in counts(w):
        raise ValueError("The requested length is absent.")
    while length:
        p, w = next((i, v) for i, v in moves(w) if length-1 in counts(v))
        length -= 1
        yield p, w


def mixed(w, length):
    s = counts(w)
    return length not in s and min(s) < length < max(s)


def last_fork(w, hole):
    """Follow a prefix that preserves both sides of the missing length."""
    if not mixed(w, hole):
        raise ValueError("The requested integer is not an interior hole.")
    path = []
    k = hole
    while True:
        edges = list(moves(w))
        step = next(((i, v) for i, v in edges if mixed(v, k-1)), None)
        if step is None:
            break
        i, w = step
        path.append(i)
        k -= 1
    (i, u), (j, v) = edges
    a, b, c = w[i:i+3]
    assert j == i+1 and c == b+1 and (a == b >= 2 or a == b+1)
    assert min(counts(u)) == k and set(counts(v)) == {k-2}
    return path, w, i, k


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("letters", type=int, nargs="*", help="Positive Fibonacci indices")
    parser.add_argument("--length", type=int, help="Display a play of this length")
    parser.add_argument("--hole", type=int, help="Locate a fork for this missing length")
    args = parser.parse_args()
    w = tuple(args.letters)
    if any(x < 1 for x in w):
        parser.error("Every letter must be a positive index.")
    s = counts(w)
    print("Length and number of plays")
    for k in sorted(s):
        print(f"{k:6}  {s[k]}")
    print("Holes", [k for k in range(min(s), max(s)) if k not in s])
    if args.length is not None:
        if args.length not in s:
            parser.error("Choose an attainable length.")
        print("Start", w)
        for i, v in realize(w, args.length):
            print(f"  position {i} -> {v}")
    if args.hole is not None:
        if not mixed(w, args.hole):
            parser.error("Choose an interior hole.")
        path, y, i, k = last_fork(w, args.hole)
        print("Prefix positions", path)
        print("Fork word", y)
        print("Window", y[i:i+3], "at position", i)
        print("Residual hole", k)
        for j, v in moves(y):
            print(f"  position {j} -> {v}, remaining lengths {sorted(counts(v))}")


if __name__ == "__main__":
    main()
