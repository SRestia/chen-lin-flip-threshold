"""Exact outer bounds for the finite spider core in spider-pairing-audit.md."""

from fractions import Fraction as F
from math import prod


def envelope(q, steps):
    beta = F(1, 2) - q
    means = [F(1), F(1), 1-q]
    while len(means) < steps:
        means.append(means[-1] - means[-2]/2 + beta*means[-3])
    return [2*a for a in means]


def quarter(steps):
    means = list(map(F, [1, 1, '3/4', '1/2', '3/8', '5/16', '17/64']))
    contractions = {p: 2*means[p-1] for p in range(4, 8)}
    while len(means) < steps:
        j = len(means)
        means.append(min(c*means[j-p] for p, c in contractions.items()))
    return [2*a for a in means]


def core(weights):
    gains = prod(max(1, w) for w in weights)
    last = max(i+1 for i, w in enumerate(weights) if w*gains > 1)
    assert all(w*gains < 1 for w in weights[-7:])
    weights = weights[:last]
    bound_n = [F(1)]
    bound_m = [F(1)]
    for length, w in enumerate(weights, 1):
        # Max product among subsets with total length n or cardinality m.
        for table, step in ((bound_n, length), (bound_m, 1)):
            before = len(table)
            table.extend([F(0)]*step)
            for index in reversed(range(before)):
                candidate = w*table[index]
                if candidate > table[index+step]:
                    table[index+step] = candidate
    return last, max(i for i,v in enumerate(bound_n) if v>1), max(i for i,v in enumerate(bound_m) if v>1)


if __name__ == "__main__":
    for q in (F(1,10), F(11,100), F(3,25), F(1,8)):
        print(q, core(envelope(q, 140)), flush=True)
    print("q>=1/4", core(quarter(140)))
