#!/usr/bin/env python3
"""Exact rational witnesses for 1.74 < lambda < 1.76.

Every middle word has k = n-1 bits. The first and last bits are 1.
A 1 on an odd position cuts row A, on an even position row B.
Consecutive 1s are forbidden. All blocks are even except the outer
singletons, so a completed word is admissible exactly when there is
no cycle. The graph is a multigraph, so two parallel edges are a cycle.
Only the Python 3 standard library is used.
"""
from fractions import Fraction


def enumerate_words(limit):
    # Vertices are numbered from 1 through limit + 1.
    parent = list(range(limit + 2))
    changes = []
    last = [0, 1]  # positions of the latest cuts on B and A
    viable = [0] * (limit + 1)
    middle = [0] * (limit + 1)

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    def close(stop):
        # Close one even block in the row determined by stop's parity.
        # Its pairs are (start+1, stop), (start+2, stop-1), ...
        start = last[stop % 2]
        for j in range((stop - start) // 2):
            a, b = root(start + 1 + j), root(stop - j)
            if a == b:
                return False
            changes.append(a)
            parent[a] = b
        return True

    def restore(mark):
        while len(changes) > mark:
            j = changes.pop()
            parent[j] = j

    def visit(i):
        # The latest 1 is at i. Only completed blocks have been drawn.
        row = i % 2
        old, last[row] = last[row], i
        viable[i] += 1
        mark = len(changes)
        # If k=i, row 'row' ends in a singleton. Complete the other row.
        if close(i + 1):
            middle[i] += 1
        restore(mark)
        # Otherwise choose the next 1, leaving at least one 0 between cuts.
        for j in range(i + 2, limit + 1):
            if close(j):
                visit(j)
            restore(mark)
        last[row] = old

    visit(1)
    return viable, middle


def main():
    length = 20
    viable, middle = enumerate_words(2 * length - 1)
    # An acyclic prefix of given length ending in 0 pads a shorter viable
    # prefix with zeroes. The suffix counts agree by reflection and row swap.
    a = sum(viable[:length])
    b = viable[length]
    print("M[0..39] =", middle)
    print("Prefix counts ending in 0 and 1 =", a, b)

    x, y = Fraction(25, 44), Fraction(50, 87)
    lower = sum(m * y**k for k, m in enumerate(middle[:21]))
    partial = sum(m * x**k for k, m in enumerate(middle))
    # For k>=2L, the two L-bit ends are disjoint. Count every assignment
    # of the middle k-2L bits respecting the no-11 rule at and between the
    # ends. The transfer matrix is T=[[1,1],[1,0]]. Summing
    # x^k (a,b) T^(k-2L+1) (a,b)^t over k>=2L gives the following bound.
    assert 1 - x - x*x > 0
    tail = x**(2 * length) * ((1+x)*a*a + 2*a*b + x*b*b) / (1 - x - x*x)
    assert lower > 1
    assert partial + tail < 1
    print("M(50/87) >= ", lower, "~", float(lower))
    print("M(25/44) <= ", partial + tail, "~", float(partial + tail))
    print("Partial and tail contributions:", float(partial), float(tail))


if __name__ == "__main__":
    main()
