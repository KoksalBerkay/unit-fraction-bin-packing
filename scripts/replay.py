#!/usr/bin/env python3
"""Small exact replay of the arithmetic and examples, using only Python 3."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm


def is_prime(p):
    if p < 2 or p % 2 == 0:
        return p == 2
    return all(p % d for d in range(3, isqrt(p) + 1, 2))


def primes_after(lower, number, skip=1):
    """Trial division is intentional: the paper only requires a polynomial range."""
    result = []
    for p in range(lower + 1, 2 * (lower + number + skip + 1) ** 2 + 1):
        if gcd(p, skip) == 1 and is_prime(p):
            result.append(p)
            if len(result) == number:
                return result
    if not number:
        return []
    raise RuntimeError("Need more primes in the stated range")


def prime_factors(n):
    result = []
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        result.append(n)
    return result


def has_subset(weights, target):
    D = lcm(target.denominator, *(w.denominator for w in weights))
    T = target * D
    reachable = {0}
    for w in weights:
        tick = w * D
        assert tick.denominator == 1
        reachable |= {u + tick.numerator for u in reachable if u + tick.numerator <= T}
    return T.numerator in reachable


def source_stage(clauses):
    positions, groups, ref = 0, {}, []
    rows = []
    for clause in clauses:
        row = {}
        for literal in clause:
            if not literal or len(clause) > 3:
                raise ValueError("Use signed nonzero literals in clauses of length at most 3")
            groups.setdefault(abs(literal), []).append(positions)
            row[positions] = 1 if literal > 0 else -1
            positions += 1
        ref.append(positions)
        row[positions] = len(clause) - 2
        positions += 1
        rows.append(row)
    assert clauses
    for group in [*groups.values(), ref]:
        rows.extend({a: 1, b: -1} for a, b in zip(group, group[1:]))
    n = max(2, positions)
    while gcd(n, 55) != 1:
        n += 1
    count_rows = n - 1
    p = primes_after(165 * n + len(rows) + count_rows + 8, len(rows) + count_rows)
    weights = []
    for i in range(n):
        left = Fraction(1, p[i]) if i + 1 < n else 0
        right = Fraction(1, p[i - 1]) if i else 0
        correction = sum(Fraction(row.get(i, 0), prime)
                         for row, prime in zip(rows, p[count_rows:]))
        weights.extend((1 + left - right + sg * correction) / (3 * n) for sg in (1, -1))
    assert sum(weights) == Fraction(2, 3)
    assert all(0 < x < 1 and gcd(x.denominator, 55) == 1 for x in weights)
    return weights


def target_stage(weights, S=(), F=165):
    """Return bundles as counts *for inspection*, not as the decision input."""
    assert sum(weights) == Fraction(2, 3)
    assert all(gcd(w.denominator, 55) == 1 and 0 < w < 1 for w in weights)
    H = (len(S) + 2) * F * sum(x.denominator for x in weights) + F + 33
    quanta = primes_after(H, len(weights))
    result = []
    for x, q in zip(weights, quanta):
        a, d = x.numerator, x.denominator
        V = 1
        for p in prime_factors(F):
            if d % p:
                V *= p
        residue = pow(a * q, -1, d) if d > 1 else 0
        w = residue + d * (((1 - residue) * pow(d, -1, V)) % V) if V > 1 else residue
        options = (w + (j + 1) * d * V for j in range(len(S) + 1))
        c = next(c for c in options if gcd(c, F) == 1 and all(c % p for p in S))
        k, remainder = divmod(a * q * c - 1, d)
        assert not remainder and 0 < k < q * c and c <= H
        assert k * Fraction(1, q * c) + Fraction(1, d * q * c) == x
        result.append((q * c, k, d * q * c))
    return result


def sat(clauses):
    variables = sorted({abs(v) for clause in clauses for v in clause})
    for flags in product((False, True), repeat=len(variables)):
        value = dict(zip(variables, flags))
        if all(sum(value[abs(x)] == (x > 0) for x in clause) == 1 for clause in clauses):
            return True
    return False


def main():
    tests = [[(1, 2, 3)], [(1, 1, 1)], [(1, -1, 2)], [(), (1, 2, 3)],
             [(1, 2, 3), (-1, -2, -3)], [(1,), (-1,)], [(1,), (-2,)]]
    for clauses in tests:
        assert sat(clauses) == has_subset(source_stage(clauses), Fraction(1, 3))
    for weights, yes in [([Fraction(1, 3)] * 2, True), ([Fraction(2, 9)] * 3, False)]:
        assert has_subset(weights, Fraction(1, 3)) == yes
        groups = target_stage(weights)
        pieces = sum(k + 1 for _, k, _ in groups) + 4 + 8
        assert sum(k * Fraction(1, d) + Fraction(1, tag) for d, k, tag in groups) == Fraction(2, 3)
        print(f"CRT demo: source YES={yes}; {len(groups)} bundles, {pieces} explicitly listed items")
    no_case = [2, 3, 3, 5, 5, 5, 5, 30]
    assert sum(Fraction(1, d) for d in no_case) == 2
    assert not has_subset([Fraction(1, d) for d in no_case], Fraction(1))
    # An actual split of the two bundles 1/3, 1/3 at the local arithmetic level.
    assert 2 * Fraction(1, 28) + Fraction(1, 84) == Fraction(1, 3) - Fraction(1, 4)
    assert 13 * Fraction(1, 52) == Fraction(1, 4)
    assert 17 * Fraction(1, 52) + Fraction(1, 156) == Fraction(1, 3)
    print(f"{len(tests)} SAT/source checks; two bounded CRT encodings; exact-volume and split examples passed.")


if __name__ == "__main__":
    main()
