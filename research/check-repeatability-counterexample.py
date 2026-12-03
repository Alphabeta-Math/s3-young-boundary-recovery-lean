#!/usr/bin/env python3
"""Exact integer identities for one consulted-source side claim, not the protocol."""
import json


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)]


def transpose(a):
    return [list(x) for x in zip(*a)]


def add(a, b):
    return [[a[i][j] + b[i][j] for j in range(3)] for i in range(3)]


m0 = [[0, 1, 0], [1, 0, 0], [0, 0, 0]]
m1 = [[0, 0, 0], [0, 0, 0], [0, 0, 1]]
identity = [[int(i == j) for j in range(3)] for i in range(3)]
zero = [[0] * 3 for _ in range(3)]
effects = [mul(transpose(m), m) for m in [m0, m1]]
assert add(*effects) == identity
for a, ma in enumerate([m0, m1]):
    for b, mb in enumerate([m0, m1]):
        mba = mul(mb, ma)
        assert mul(transpose(mba), mba) == (effects[a] if a == b else zero)
assert mul(m0, m0)[0][0] == 1 and m0[0][0] == 0
print(json.dumps({
    'kraus_complete': True,
    'repeatability_gram_identities_for_all_four_pairs': True,
    'M0_squared_00': 1,
    'M0_00': 0,
    'consequence': 'M0 squared cannot equal c M0 for any complex scalar c',
    'scope': 'An unrelated repeatability side claim; no project endpoint changes',
}, indent=2))
