#!/usr/bin/env python3
"""Exact enumeration for the retained-x/missing-x domination obstruction.

Vertices are o=0, y=1, z=2, x=3.  The edge z-x is open with
probability one; the other five K4 edges are independent with probability t.
No floating-point approximation or random sampling is used.
"""
from __future__ import annotations

import itertools
import sympy as sp

V = range(4)
O, Y, Z, X = V
EDGES = list(itertools.combinations(V, 2))
t = sp.symbols("t")
PROBS = [t, t, t, t, t, sp.Integer(1)]
SUBSETS = [
    frozenset(es)
    for n in range(len(EDGES) + 1)
    for es in itertools.combinations(EDGES, n)
]


def components(edges):
    parent = list(V)

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for a, b in edges:
        a, b = find(a), find(b)
        if a != b:
            parent[a] = b
    return [find(a) for a in V]


COMPONENTS = [components(es) for es in SUBSETS]
SUBSET_PROBS = [
    sp.expand(
        sp.prod(PROBS[EDGES.index(e)] for e in es)
        * sp.prod(1 - PROBS[EDGES.index(e)] for e in EDGES if e not in es)
    )
    for es in SUBSETS
]


def joint(vertices):
    vertices = frozenset(vertices)
    root = next(iter(vertices))
    return sp.expand(
        sum(
            weight
            for weight, comp in zip(SUBSET_PROBS, COMPONENTS)
            if all(comp[v] == comp[root] for v in vertices)
        )
    )


a = sp.expand(1 - (1 - t) ** 2)
T3 = joint([O, Y, Z])
c = joint([O, X])  # connection to the supernode W={z,x}
d = joint([O, Y])
assert d == sp.expand(t + (1 - t) * a**2)

assert joint([O, Z, X]) == c
assert joint([Y, Z, X]) == c
assert joint([O, Z]) == c
assert joint([Y, X]) == c
assert joint([Y, Z]) == c
assert joint([Z, X]) == 1
assert joint([O, X, Y]) == T3

# The three completed missing-x products and the three residual shapes.
A0 = sp.expand(T3 * joint([Y, X]) * joint([O, Z, X]))
A1 = sp.expand(T3 * joint([Z, X]) * joint([O, Y, X]))
A2 = sp.expand(T3 * joint([Y, Z, X]) * joint([O, X]))
D = sp.expand(joint([O, Z, X]) * joint([Z, Y]) * joint([O, X, Y]))
E = sp.expand(joint([O, Z, X]) * joint([Z, X, Y]) * joint([O, Y]))
F = sp.expand(joint([O, X, Y]) * joint([X, Y, Z]) * joint([O, Z]))
Asum = sp.expand(A0 + A1 + A2)

assert D == A0
assert F == A2
assert A0 == sp.expand(T3 * c**2)
assert A1 == sp.expand(T3**2)
assert A2 == sp.expand(T3 * c**2)
assert E == sp.expand(c**2 * d)
assert sp.limit(c / t, t, 0) == 2
assert sp.limit(d / t, t, 0) == 1
assert sp.limit(T3 / t**2, t, 0) == 8
assert sp.limit(E / t**3, t, 0) == 4
assert sp.limit(Asum / t**4, t, 0) == 128
assert sp.limit(t * E / Asum, t, 0) == sp.Rational(1, 32)

print("c = P(0<->W) =", sp.expand(c), "=", sp.factor(c))
print("d = P(0<->y) =", sp.expand(d), "=", sp.factor(d))
print("T3 =", sp.expand(T3), "=", sp.factor(T3))
for name, value in (("A0", A0), ("A1", A1), ("A2", A2), ("D", D), ("E", E), ("F", F)):
    print(f"{name} =", sp.expand(value), "=", sp.factor(value))
print("A0+A1+A2 =", sp.expand(Asum), "=", sp.factor(Asum))
print("lim c/t = 2; lim d/t = 1; lim T3/t^2 = 8")
print("lim E/t^3 = 4; lim (A0+A1+A2)/t^4 = 128")
print("lim t*E/(A0+A1+A2) = 1/32")
print("No universal constant can bound E by A0+A1+A2.")
