"""Finite consistency tests for §§9–12. Python 3, standard library only."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import isqrt, factorial, gcd
from pathlib import Path
import json
import sys


def evaluate(poly, t):
    s = 0
    for a in reversed(poly):
        s = s*t + a
    return s


def integer_rank(matrix):
    """Fraction-free row operations over Q. Rows are lists of integers."""
    A = [list(row) for row in matrix]
    k = 0
    for i in range(len(A[0])):
        j = next((j for j in range(k, len(A)) if A[j][i]), None)
        if j is None:
            continue
        A[k], A[j] = A[j], A[k]
        pivot = A[k][i]
        for j in range(k+1, len(A)):
            a = A[j][i]
            if not a:
                continue
            A[j] = [pivot*x - a*y for x,y in zip(A[j], A[k])]
            d = gcd(*A[j])
            if d:
                A[j] = [x//d for x in A[j]]
        k += 1
    return k


def span(poly, W):
    """Multiples by 1,u,u^2,u^3 in Q[u]/(poly)."""
    row = list(W) + [0]*(4-len(W))
    for _ in range(4):
        yield row
        row = [x-row[3]*y for x,y in zip([0]+row[:3], poly)]


def square(n):
    return n >= 0 and isqrt(n)**2 == n

def descent(n=8):
    # A rational root of a monic integer quartic is integral, and its
    # absolute value is bounded by 1+max absolute coefficient.
    counts = dict(quartics=0, constrained=0, common=0, rational=0,
                  nonsplit=0, repeated_integer_roots=0)
    Ws = [(0,), (1,), (0,1), (1,1), (-1,1), (0,0,1),
          (-1,0,1), (1,0,1), (-2,0,1), (0,-2,0,1), (0,2,0,1)]
    for p,q,r in product(range(-n,n+1), repeat=3):
        P = (r,q,p,0,1)
        D = (q,2*p,0,4)
        A = list(span(P,D))
        counts["quartics"] += 1
        roots = [u for u in range(-n-1,n+2)
                 if evaluate(P,u) == evaluate(D,u) == 0]
        assert len(roots) <= 2 and len({u*u for u in roots}) <= 1
        for u in roots:
            d = 6*u*u + p
            assert d*d == p*p + 12*r
            assert 2*d**3 == 2*p**3 - 72*p*r + 27*q*q
            counts["repeated_integer_roots"] += 1
        for W in Ws:
            rows = A + list(span(P,W))
            common = integer_rank(rows) < 4
            integer = any(evaluate(W,u) == 0 for u in roots)
            assert not integer or common
            w0,w1,w2,w3 = list(W) + [0]*(4-len(W))
            E = (q == 0 and 4*r == p*p and
                 2*w0 == p*w2 and 2*w1 == p*w3)
            pred = common and (not E or square(-2*p))
            assert integer == pred, (P, W, roots, common, E)
            counts["constrained"] += 1
            counts["common"] += common
            counts["rational"] += integer
            if common and not integer:
                counts["nonsplit"] += 1
    assert counts["nonsplit"] > 0
    return counts


def slopes():
    # Solve the four linear equations on the lower coefficients of
    # a quartic with specified leading coefficient and two double roots.
    n = 0
    T = range(-11,12)
    for a,b in combinations(T,2):
        M = [[1,x,x*x,x**3] for x in [a,b]]
        M += [[0,1,2*x,3*x*x] for x in [a,b]]
        assert integer_rank(M) == 4
        for c in (-7,-1,1,9):
            f = [c*a*a*b*b,-2*c*a*b*(a+b),c*(a*a+4*a*b+b*b),-2*c*(a+b),c]
            D = [i*f[i] for i in range(1,5)]
            assert all(evaluate(f,x) == evaluate(D,x) == 0 for x in [a,b])
            assert evaluate(f,Q(a+b,2)) == Q(c*(a-b)**4,16)
            for x in T:
                assert evaluate(f,x) == c*(x-a)**2*(x-b)**2
                n += 1
    return n


def contacts():
    # N intervals between quadratic zeros. Each interval allows any
    # subset of the two signs. Test every mask including the empty one.
    tests = smooth = 0
    for n in range(1,8):
        paths = list(product((1,2),repeat=n))
        for mask in product(range(4),repeat=n):
            sign = next((p for p in paths if
                         all(x & y for x,y in zip(p,mask)) and
                         all(a != b for a,b in zip(p,p[1:]))), None)
            # Propagate the signed derivative choices independently.
            possible = mask[0]
            for m in mask[1:]:
                possible = m & (((possible & 1)<<1) + ((possible & 2)>>1))
            assert (sign is not None) == bool(possible)
            smooth += bool(possible)
            tests += 1
    return tests, smooth


def pulses():
    # W^(k) = P_k(v) * (1+v^2)^(1/2-k); compare with the Taylor
    # coefficients of sqrt(1+v^2) and test nonconstant increments.
    P = [1]
    c = Q(1)
    n = 0
    for k in range(1,129):
        prev = P
        P = [0]*(len(prev)+1)
        for i,t in enumerate(prev):
            if i:
                P[i-1] += i*t
            P[i+1] += (i+3-2*k)*t
        if k%2 == 0:
            m = k//2
            c *= Q(3-2*m,2*m)
            assert abs(c) >= Q(1,2**k)
            assert P[0] == factorial(k)*c
            assert evaluate(P,1)**2 != P[0]**2 * 2**(2*k-1)
        else:
            assert P[0] == 0 and P[1] != 0
        n += 1
    return n


def analytic_coefficient(b):
    """Power-series square test to the first nonzero coefficient."""
    h = next((i for i,x in enumerate(b) if x), None)
    if h is None:
        return True
    if h%2 or b[h]<0:
        return False
    # Here the leading coefficient is exactly 1. Independently recover
    # the unique positive unit and square it through the supplied order.
    assert b[h] == 1
    u = [Q(1)]
    for i in range(1,len(b)-h):
        u.append((Q(b[h+i])-sum(u[l]*u[i-l] for l in range(1,i)))/2)
    assert [sum(u[l]*u[i-l] for l in range(i+1))
            for i in range(len(u))] == list(b[h:])
    return True


def layers():
    count = 0
    for k in range(1,17):
        membership = [int(n>=k) for n in range(16)]
        b = [0,0]+membership[2:]
        predicted = not membership[1] and analytic_coefficient(b)
        assert predicted == (k%2 == 0)
        for j,l in product(range(1,17),repeat=2):
            if not k%2 == j%2 == l%2:
                continue
            h = min(k,j,l)
            mask = [int(n>=k or n>=j or n>=l) for n in range(16)]
            assert (mask+[1]).index(1) == h
            assert predicted == (not mask[1] and analytic_coefficient([0,0]+mask[2:]))
            count += 1
    return count


def sign_test():
    # The earlier open set controls all competing j simultaneously.
    # Use integer-scaled tau and vary the first certificate index.
    steps = 0
    for j,tau,d in product(range(1,13),range(1,11),range(13)):
        def score(i):
            return 0 if i<2*j else tau+i-2*j

        for m in range(1,64):
            active = [i for i in range(1,m+1) if
                      score(2*i)>0 and score(2*i-1)*m<32
                      and not (i==j and d and m>=d)]
            if m>=j and m*tau>=32:
                assert active == ([] if d and m>=d else [j])
            steps += 1
    return steps


def run():
    result = descent()
    result["slope_values"] = slopes()
    result["sign_masks"], result["smooth_masks"] = contacts()
    result["pulse_orders"] = pulses()
    result["compatible_charts"] = layers()
    result["sign_stages"] = sign_test()
    return result


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Use Python without optimization.")
    counts = run()
    report = Path(__file__).with_name("quartic-checks.json")
    if report.exists():
        assert counts == json.loads(report.read_text(encoding="utf-8"))
    print(json.dumps(counts, indent=2, sort_keys=True))
