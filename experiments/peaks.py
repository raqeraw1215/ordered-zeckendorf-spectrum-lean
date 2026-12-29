"""Replay the symbolic joins printed in the manuscript at small parameters."""
from itertools import product
from check import moves


def row(a, b, c):
    # In a competitive triple, each comparison has exactly three cases.
    t = max(1, b-2)
    if a == b:
        if c == b:
            return ("LL", "R", (1, 2)) if b == 1 else ("LR", "RL", (t, b, b+1))
        if c == b+1:
            return ("LL", "R", (1, 3)) if b == 1 else ("LRL", "R", (b, b+2))
        if c < t:
            return "LRL", "RLR", (c, t, b+1)
        if c == t:
            return "LR", "RLR", (t, t, b+1)
        return "LRL", "RR", (b, b+1)
    if a+1 == b:
        if c == b:
            return "LL", "RL" if b == 2 else "RLL", (b, b+1)
        if c == b+1:
            return "LL", "R", (a, a+3)
        return "LL", "RR" if c == a else "RLR", (c, a+2)
    if c < b:
        return "LRL", "RLR", (c, b, a)
    if c == b:
        if b == 1:
            return ("LLL", "RL", (1, 3)) if a == 2 else ("LRL", "RL", (2, a))
        return "LRL", "RL" if a == b+1 else "RLR", (t, b+1, a)
    if a == b+1:
        return "LLL", "R", (a, b+2)
    if a == b+2:
        return "LRR", "RL", (b, b+3)
    return "LRL", "RL", (b+2, a)


def play(w, path):
    for x in path:
        w = dict(moves(w))["LR".index(x)]
    return w


if __name__ == "__main__":
    total = exceptions = 0
    for w in product(range(1, 36), repeat=3):
        if len(list(moves(w))) != 2:
            continue
        a, b, c = w
        L, R, end = row(a, b, c)
        assert L.startswith("L") and R.startswith("R")
        assert play(w, L) == play(w, R) == end, w
        double = (a == b >= 2 or a == b+1) and c == b+1
        assert max(len(L), len(R)) <= 3
        assert (abs(len(L)-len(R)) == 2) == double
        total += 1
        exceptions += int(double)
    print(f"Replayed {total} joins, including {exceptions} exceptional windows.")
    assert total == 9061
