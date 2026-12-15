"""Independent finite consistency checks. Python 3 standard library only."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib
import sys


def check_gaps():
    count = 0
    for n in range(1, 10):
        cells = [(Q(1), 1+Q(5, 4*3**(n+1)))]
        for j in range(n+1):
            start = 0 if not j else 1+Q(1, 3**j)
            width = Q(1, 4*3**j)
            for word in product((0, 1), repeat=n):
                a = start + width*sum(Q(2*b, 3**i) for i,b in enumerate(word,1))
                cells.append((a, a+width/3**n))
        cells.sort()
        assert min(cells[i+1][0]-cells[i][1] for i in range(len(cells)-1)) >= Q(1,4*3**(2*n))
        assert cells[0][0] == 0 and cells[-1][1] == Q(17,12)
        count += len(cells)
    print("Cantor intervals checked:", count)


def check_codes():
    # A finite branch with delayed invalidation of its closed certificates.
    count = 0
    for word in product((0,1), repeat=7):
        for bad in range(8):
            # The first bad test has one-based index bad. Zero means none.
            for cut in range(8):
                ranks = []
                for n in range(1,14):
                    done = sum(word[:n])
                    passed = [0]
                    for m in range(1,done+1):
                        cert_ok = all(not (i == bad and n >= 9) for i in range(1,m+1))
                        if m <= cut and cert_ok:
                            passed.append(m)
                    ranks.append(max(passed))
                target = min(sum(word),cut,bad-1 if bad else 7)
                assert ranks[-5:] == [target]*5
                assert all(rank <= i+1 for i,rank in enumerate(ranks))
                count += 1
    print("Delayed-certificate cases checked:", count)


def check_gauss():
    # The graph numerator from Sections 3 and 8, in rational arithmetic.
    count = 0
    for i,j,k,l in product(range(-4,5), repeat=4):
        t, a, ay, ayy = Q(i,4), Q(abs(j),64), Q(k,64), Q(l,64)
        N=(t*t+2*a)*(1+t*t*ayy)-4*t*t*ay*ay
        assert N >= (t*t+a)/2
        y=Q(k,4)
        p=Q(abs(l),4)
        # N = (t^2+y^3+p)(1+3t^2 y)-9t^2 y^4.
        derivative=2*t*(1+3*t*t*y)+6*t*y*(t*t+y**3+p)-18*t*y**4
        assert derivative == 2*t*(1+6*y*t*t-6*y**4+3*y*p)
        count += 1
    print("Graph checks:", count)


def check_precision():
    # Enumerate the critical finite orders in the two valuation cases.
    count = 0
    for n in range(3,101):
        m=3*n-4
        L=2*n//3-1
        p=(n+2)//3
        assert p+L==n-1 and L<=2*p-1 and p+2*L==n+L-1
        for d in range(2,n):
            for e in range(d):
                assert d+2*e < m and m-2*e >= n and m-e >= n
                if e<=L:
                    assert n+L-e>=n
                elif d%2==0:
                    assert e+d//2>=n
                count += 1
        for h in range(n):
            assert 2*h < m
            for e in range(h+1):
                d=2*h-2*e
                if d>=n:
                    assert e<=L<=n-2 and m-2*e>=n and n+L-e>=n
                    count+=1
        d=n-1
        # Modulo u^2=-3x^d, O_i have orders d-1,d and all E_i vanish.
        assert min(d+2*e for e in (d-1,d)) == m-1
        assert d < n
    print("Finite-order inequalities checked:", count)
    print("Sharpness family checked at all n from 3 to 100.")


def verify_files():
    root=Path(__file__).resolve().parent
    manifest=root/"SHA256SUMS"
    if not manifest.exists():
        return
    for row in manifest.read_text(encoding="utf-8").splitlines():
        digest, filename=row.split("  ",1)
        assert Path(filename).name == filename
        assert hashlib.sha256((root/filename).read_bytes()).hexdigest()==digest,filename
    print("Release checksums match.")


if __name__=="__main__":
    if not __debug__:
        sys.exit("Run with assertions enabled.")
    check_gaps()
    check_codes()
    check_gauss()
    check_precision()
    verify_files()
    print("Finite checks passed. The mathematical proofs are in paper.pdf.")
