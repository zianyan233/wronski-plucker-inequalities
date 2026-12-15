"""Exact replay of the Plücker tests. Requires Python 3.10+ only."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Run without -O. Assertions are the verification checks.")


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def add(p, q):
    r = [F(0)] * max(len(p), len(q))
    for a in (p, q):
        for i, v in enumerate(a):
            r[i] += v
    return trim(r)


def mul(p, q):
    r = [F(0)] * (len(p) + len(q))
    for i, v in enumerate(p):
        for j, w in enumerate(q):
            r[i + j] += v * w
    return trim(r)


def deriv(p):
    return [i * p[i] for i in range(1, len(p))]


def divide(p, q):
    p = trim(p)
    r = [F(0)] * (len(p) - len(q) + 1)
    while len(p) >= len(q):
        k = len(p) - len(q)
        r[k] = F(p[-1], q[-1])
        p = add(p, [F(0)] * k + [-r[k] * v for v in q])
    return trim(r), p


def sturm(p):
    """Count distinct negative roots after removing zero roots and the gcd."""
    p = trim(p)
    assert p
    while p[0] == 0:
        p = p[1:]
    if len(p) == 1:
        return True
    a, b = p, deriv(p)
    while b:
        a, b = b, divide(a, b)[1]
    f, rem = divide(p, a)
    assert not rem and f[0]
    chain = [f, deriv(f)]
    while len(chain[-1]) > 1:
        rem = divide(*chain[-2:])[1]
        assert rem
        chain.append([-v for v in rem])

    def changes(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    neg_inf = changes(q[-1] * (-1)**(len(q)-1) for q in chain)
    zero = changes(q[0] for q in chain)
    return neg_inf - zero == len(f) - 1


@cache
def signs(d):
    return [(s, (-1)**sum(u > v for i, u in enumerate(s) for v in s[i+1:]))
            for s in permutations(range(d))]


def det(a):
    return sum(e * prod(a[i][j] for i, j in enumerate(s)) for s, e in signs(len(a)))


def direct_wronskian(a):
    # Differentiate the basis entries in ordinary powers, then take the determinant.
    M = []
    for row in a:
        derivatives = [trim([F(v, factorial(j)) for j, v in enumerate(row)])]
        for _ in range(1, len(a)):
            derivatives.append(deriv(derivatives[-1]))
        M.append(derivatives)
    out = []
    for s, e in signs(len(a)):
        term = [e]
        for i, j in enumerate(s):
            term = mul(term, M[i][j])
        out = add(out, term)
    return out


def contains(t, u):
    return all(a >= b for a, b in zip(t, u))


@cache
def tableaux(t, u):
    if t == u:
        return 1
    if not contains(t, u):
        return 0
    return sum(tableaux(t[:i] + (a-1,) + t[i+1:], u)
               for i, a in enumerate(t)
               if a > u[i] and (i+1 == len(t) or a > t[i+1]))


def f(t):
    return tableaux(t, (0,)*len(t))


@cache
def mass(t, u):
    return F(comb(sum(t), sum(u)) * f(u) * tableaux(t, u), f(t))


@cache
def shapes(d, m):
    return {tuple(reversed([v-i for i, v in enumerate(s)])): s
            for s in combinations(range(m), d)}


def data(a):
    d, m = len(a), len(a[0])
    cols = shapes(d, m)
    delta = {u: det([[row[j] for j in s] for row in a]) for u, s in cols.items()}
    top = max((u for u in cols if delta[u]), key=sum)
    assert all(contains(top, u) for u in cols if delta[u])
    N = d * (m-d)
    q = {}
    for u in cols:
        k = sum(u)
        q[u] = [F(0)] * (N-k+1)
        for t in cols:
            if delta[t] and contains(t, u):
                j = sum(t) - k
                q[u][j] += F(f(u) * tableaux(t, u), factorial(k)*factorial(j)) * delta[t]
    p = trim(q[(0,)*d])
    assert p == direct_wronskian(a)
    assert len(p)-1 == sum(top)
    for k in range(N+1):
        for j in range(N-k+1):
            target = p[j+k]*comb(j+k, k) if j+k < len(p) else F(0)
            assert sum(q[u][j] for u in q if sum(u) == k) == target
    return delta, top, q, p


def kernels(p, N):
    # Compute F(e1,e2) in the elementary symmetric basis via Newton's recurrence.
    H = [{(0, 0): 2}, {(1, 0): 1}]
    for _ in range(2, len(p)):
        h = {(i+1, j): v for (i, j), v in H[-1].items()}
        for (i, j), v in H[-2].items():
            h[i, j+1] = h.get((i, j+1), 0) - v
        H.append(h)
    C = {}
    for i, v in enumerate(p):
        for j in range(i+1):
            for (a, b), c in (H[i-j] if i > j else {(0, 0): 1}).items():
                C[a, b+j] = C.get((a, b+j), F(0)) + c * v * p[j]
    K = [[[F(0)] * (N-k+1) for _ in range(N-k+1)] for k in range(N+1)]
    for (a, b), c in C.items():
        for k in range(b+1):
            for i in range(a+1):
                K[k][i+b-k][a-i+b-k] += c * comb(b, k) * comb(a, i)
    assert all(K[0][i][j] == x*y for i, x in enumerate(p) for j, y in enumerate(p))
    return K


def psd(A):
    # Exact symmetric elimination, including the zero-pivot case.
    M = [r[:] for r in A]
    assert M == [list(r) for r in zip(*M)]
    for i, row in enumerate(M):
        if row[i] < 0:
            return False
        if row[i] == 0:
            if any(row[i+1:]):
                return False
            continue
        for j in range(i+1, len(M)):
            for l in range(i+1, len(M)):
                M[j][l] -= row[j] * row[l] / row[i]
    return True


def B(K, q, t, k):
    M = [row[:] for row in K[k]]
    for u, v in q.items():
        if sum(u) == k and contains(t, u):
            L = mass(t, u)
            for i, x in enumerate(v):
                for j, y in enumerate(v):
                    M[i][j] -= x*y/L
    return M


def check(a):
    delta, top, q, p = data(a)
    D = (len(a[0])-len(a),)*len(a)
    target = sturm(p)
    sign = all(v*p[-1] >= 0 for v in delta.values())
    if not sign:
        assert not target
        return False, False
    K = kernels(p, sum(D))
    for t in {top, D}:
        assert all(psd(B(K, q, t, k)) for k in range(1, sum(D)+1)) == target
    return target, True


def rref(d, m, bound):
    for pivots in combinations(range(m), d):
        fields = [(i, j) for i, p in enumerate(pivots) for j in range(p+1, m)
                  if j not in pivots]
        for values in product(range(-bound, bound+1), repeat=len(fields)):
            rows = [[int(j == p) for j in range(m)] for p in pivots]
            for (i, j), value in zip(fields, values):
                rows[i][j] = value
            yield rows


def norm2eval(p, pair):
    # Horner's rule in the Gaussian rationals.
    x, y = pair
    a = b = F(0)
    for u in reversed(p):
        a, b = a*x-b*y+u, a*y+b*x
    return a*a + b*b


def gap(q, t, w, z):
    T = sum(x*x for x in z) - sum(x*x for x in w)
    assert T >= 0 and w[0] <= z[0]
    return norm2eval(q[(0,)*len(t)], z) - sum(
        T**sum(u) * norm2eval(q[u], w)/mass(t, u) for u in q if contains(t, u))


def shifted(t, m):
    return [[factorial(j)*comb(v, j) for j in range(m)]
            for v in reversed([u+len(t)-i-1 for i, u in enumerate(t)])]


def mass_checks():
    examined = tight = 0
    for d in range(1, 5):
        for w in range(1, 5):
            D = (w,)*d
            indices = shapes(d, d+w)
            for t in indices:
                for k in range(sum(t)+1):
                    assert sum(mass(t, u) for u in indices if sum(u) == k) == comb(sum(t), k)
                for u in indices:
                    assert 0 <= mass(t, u) <= mass(D, u)
                    examined += 1
                if sum(D) <= 9:
                    a = shifted(t, d+w)
                    delta, top, q, p = data(a)
                    assert top == t
                    assert p == [p[-1]*comb(sum(t), j) for j in range(sum(t)+1)]
                    assert all(q[u][0] == p[-1]*mass(t, u) for u in q)
                    K = kernels(p, sum(D))
                    for k in range(1, sum(D)+1):
                        assert not any(map(any, B(K, q, t, k)))
                    assert gap(q, t, (0, 0), (0, 1)) == 0
                    tight += 1
    print(f"Tableau mass comparisons {examined}, equality cases {tight}")


def mixed_minors(q):
    p = q[0, 0]
    count = 0
    for u, values in q.items():
        k = sum(u)
        if not k or not any(values):
            continue
        for shifts in combinations(range(4), 3):
            for i in range(3):
                for s in range(5):
                    if (i and shifts[i-1]+k > s) or (i < 2 and s > shifts[i+1]):
                        continue
                    rows = [[0]*r + p for r in shifts]
                    rows[i] = [0]*s + values
                    for C in combinations(range(8), 3):
                        assert det([[row[j] if j < len(row) else 0 for j in C]
                                    for row in rows]) >= 0
                        count += 1
    return count


def fibre_checks():
    planes = [(1, [F(19, 3), F(46, 3), 24, 20, 8]),
              (2, [F(-11, 3), F(8, 3), 12, 16, 8]),
              (3, [9, 6, 8, 12, 8])]
    points = list(product(range(-2, 3), repeat=2))
    minors = comparisons = 0
    for (a, g), expected in zip(planes, [97, 82, 89]):
        A = [[a, 1, 0, 0, 0], g]
        assert check(A) == (True, True)
        delta, top, q, p = data(A)
        assert top == (3, 1) and p == [9, 24, 22, 8, 1]
        D = (3, 3)
        K = kernels(p, 6)
        assert K[2][0][0] == 118
        local = 118 - B(K, q, top, 2)[0][0]
        ambient = 118 - B(K, q, D, 2)[0][0]
        assert local == expected and local > F(22**2, 6)
        print(f"Fibre a={a}, cell bound {local}, rectangle bound {ambient}, K2(0,0)=118")
        for w, z in product(points, repeat=2):
            if w[0] <= z[0] and sum(i*i for i in w) <= sum(i*i for i in z):
                assert gap(q, D, w, z) >= gap(q, top, w, z) >= 0
                comparisons += 1
        minors += mixed_minors(q)
    print(f"Two-point comparisons {comparisons}, mixed 3-row minors {minors}")


def edge_checks():
    # A nonnegative Plücker vector with nonreal Wronskian roots.
    A = [[1, 0, 0, 0], [0, 1, 0, 2]]
    assert check(A) == (False, True)
    delta, top, q, p = data(A)
    assert p == [1, 0, 1] and gap(q, (2, 2), (0, 0), (0, 1)) < 0
    # A positive root, a nonreal root and distinct complex projective lifts.
    assert check([[1, -1]]) == (False, False)
    assert check([[1, 0], [0, 1]]) == (True, True)
    assert check([[0, 0, -2]]) == (True, True)
    # Compare pairwise products with normalizing at the sum of coordinates.
    for pairs, expected in [([(0, 2), (0, 4)], True), ([(1, 1), (2, 2)], True),
                            ([(1, 0), (0, 1)], False), ([(1, 0), (-1, 0)], False)]:
        x, y = map(sum, zip(*pairs))
        lift = bool(x or y) and all(a*x+b*y >= 0 and b*x == a*y for a, b in pairs)
        pairwise = all(a*c+b*d >= 0 and a*d == b*c
                       for (a, b), (c, d) in product(pairs, repeat=2))
        assert lift == pairwise == expected
    print("Boundary, projective scaling and rejection checks passed")


def main():
    edge_checks()
    fibre_checks()
    mass_checks()
    for d, m, bound in [(1, 5, 2), (2, 4, 2), (2, 5, 1), (3, 5, 1)]:
        size = accepted = signs_only = 0
        for a in rref(d, m, bound):
            ok, signs_ok = check(a)
            accepted += ok
            signs_only += signs_ok and not ok
            size += 1
        assert accepted and signs_only
        print(f"Gr({d},{m}) entries [-{bound},{bound}], {size} planes, "
              f"{accepted} accepted, {signs_only} pass signs but fail PSD, 0 mismatches")
    print("PASS")


if __name__ == "__main__":
    main()
