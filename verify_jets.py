"""Finite exact checks of the three examples for the scalar arc criteria.

Use Python 3 with assertions enabled. All calculations use sparse polynomials
over the rationals. Keys are exponents in x,y,t. For the examples beyond
the graph case g denotes the three diagonal perturbations, optionally
followed by a common xy and yx entry. On t=0 both the perturbations and
their first derivatives vanish. The linear curvature formula suffices
there for the curvature numerator S=(det g)R and its first derivatives.

The ranges below test 256 values of each index. The manuscript gives the
arguments for arbitrary orders.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import inf

def mul(A,B):
    out = {}
    for (i,j,k),a in A.items():
        for (l,m,n),b in B.items():
            z=(i+l,j+m,k+n)
            out[z]=out.get(z,0)+a*b
    return {z:c for z,c in out.items() if c}
def difference(A,B):
    out=A.copy()
    for z,c in B.items():
        out[z]=out.get(z,0)-c
    return {z:c for z,c in out.items() if c}
def partial(A,i):
    out={}
    for z,c in A.items():
        if z[i]:
            a=list(z)
            a[i]-=1
            out[tuple(a)]=c*z[i]
    return out
def signed(P,sign):
    return {z:c*sign for z,c in P.items()}

def t0(P):
    return {z:c for z,c in P.items() if not z[2]}

def reduce_y(P,d):
    # odd parts in the y-coordinate, y = u/sqrt(3); scaling by a unit keeps valuations.
    A,B={},{}
    for (i,j,k),val in P.items():
        assert k==0
        r,b = divmod(j,2)
        e=i+r*d
        tgt = B if b else A
        tgt[e]=tgt.get(e,0)+val*(-1)**r
    return [{i:c for i,c in t.items() if c} for t in (A,B)]

def graph_polys(f):
    H=[[partial(partial(f,i),j) for j in range(3)] for i in range(3)]
    for i,j,k,l in product(range(3),repeat=4):
        S=difference(mul(H[i][k],H[j][l]),mul(H[i][l],H[j][k]))
        yield ((i,j,k,l),[S]+[partial(S,a) for a in range(3)])

def check_example(n):
    # The graph example has G=y^3+3x^(n-1)y. Its critical equation is y^2=-x^(n-1).
    d=n-1
    f={(0,2,0):Q(1,2),(0,0,4):Q(1,12),(0,3,2):Q(1,2),(d,1,2):Q(3,2)}
    P={(0,3,0):1,(d,1,0):3}
    basis=[P,partial(P,0),partial(P,1)]
    labels=['P','Px','Py']
    types=Counter()
    orders=[d] # extra pair 0 has E=0, O=a, order d
    for index,tensors in graph_polys(f):
        if index==(2,1,2,1):
            S=tensors[0]
            assert t0(S)==P
            assert t0(tensors[3])=={}
            assert S.get((0,0,2))==1
            assert all(not k%2 for (i,j,k) in S)
        for item in tensors:
            R=t0(item)
            if not R:
                types['zero']+=1
            else:
                matches=[lbl for lbl,B in zip(labels,basis) if R in (B,signed(B,-1))]
                assert len(matches)==1, (index,R)
                types[matches[0]]+=1
            E,O=reduce_y(R,d)
            assert not E
            orders.append(min(O,default=inf))
    assert len(orders)==325
    assert all(lbl in types for lbl in labels)
    # All mixed equations are identically zero. Each diagonal residual is -a*O_i^2.
    assert min(orders)==d-1
    assert min(d+2*e for e in orders)==3*n-5
    # With a nonzero leading coefficient c, the leading coefficient of Py
    # is a positive multiple of 1, c^2 or 1+c^2. r=n includes y=0 mod x^n.
    Py=basis[2]
    assert len(Py)==2 and Py[(0,2,0)]>0 and Py[(d,0,0)]>0
    for r in range(1,n+1):
        powers=[i+j*r for i,j,k in Py]
        assert min(powers)<n
    return dict(types)

def linearized_S(g,i,j,k,l):
    # At t=0 the metric is the identity and its first partials vanish.
    # S and its first derivatives there are exactly the corresponding
    # restrictions of this linear expression and its first derivatives.
    def term(a,b,c,d):
        if a!=b:
            if len(g)==4 and {a,b}=={0,1}:
                return partial(partial(g[3],c),d)
            return {}
        return partial(partial(g[a],c),d)
    return signed(difference(difference(term(i,l,j,k),term(i,k,j,l)),
                             difference(term(j,l,i,k),term(j,k,i,l))),Q(1,2))

def eval_y_x(poly):
    out={}
    for (i,j,k),v in poly.items():
        assert not k
        out[i+j]=out.get(i+j,0)+v
    return {z:c for z,c in out.items() if c}

def test_jet_bound(m):
    # m indexes mixed precision. This same pair tests diagonal precision m+1.
    beta={(1,1,0):1,(2,0,0):-1}
    gpair=[]
    for eps in [0,1]:
        P={(0,3,0):1,(2,1,0):-3,(3,0,0):2}
        if eps:
            P[(m-1,0,0)]=P.get((m-1,0,0),0)+1
        g=[mul(beta,{(0,0,3):Q(-1,3)}),
           difference({(0,0,4):Q(-1,6)},mul(P,{(0,0,2):1})),{}]
        gpair.append(g)
        for ind in product(range(3),repeat=4):
            S=linearized_S(g,*ind)
            for W in [S]+[partial(S,a) for a in range(3)]:
                val=t0(W)
                if eps==0:
                    assert not eval_y_x(val), (m,ind,val)
                elif m>=5:
                    assert min(eval_y_x(val),default=inf)>=m-2
        h=linearized_S(g,2,1,2,1)
        assert t0(h)==P and not t0(partial(h,2))
        assert partial(P,1)=={(0,2,0):3,(2,0,0):-3}
        U=t0(partial(h,0))
        V=t0(partial(linearized_S(g,2,0,2,0),2))
        assert V==beta
        # U,V are affine in y. The residual for u=sqrt(3)y is divided by sqrt(3).
        def affine(A):
            assert all(j<=1 for i,j,k in A)
            return ({z:c for z,c in A.items() if z[1]==0},partial(A,1))
        E1,O1=affine(U)
        E2,O2=affine(V)
        mixed=difference(mul(E1,O2),mul(E2,O1))
        assert mixed==({(m-1,0,0):m-1} if eps else {})
        diagonal=difference(mul(E1,E1),mul({(2,0,0):1},mul(O1,O1)))
        expected={(m,0,0):12*(m-1)}
        pos=(2*m-4,0,0)
        expected[pos]=expected.get(pos,0)+(m-1)**2
        assert diagonal==(expected if eps else {})
    diff=difference(gpair[1][1],gpair[0][1])
    assert diff=={(m-1,0,2):-1}
    return m

def mixed_sharpness(n):
    # The two normal derivative entries require opposite signs of the root.
    h=(n+2)//3
    e=n-1-h
    assert 1<=e<=2*h-1 and e==2*n//3-1
    Bplus={(e,1,0):1,(e+h,0,0):1}
    Bminus={(e,1,0):1,(e+h,0,0):-1}
    P={(0,3,0):1,(2*h,1,0):-3,(3*h,0,0):2}
    g=[mul(Bplus,{(0,0,3):Q(-1,3)}),
       difference({(0,0,4):Q(-1,6)},mul(P,{(0,0,2):1})),{},
       mul(Bminus,{(0,0,3):Q(-1,3)})]
    pairs=set()
    for ind in product(range(3),repeat=4):
        S=linearized_S(g,*ind)
        if ind==(2,1,2,1):
            assert t0(S)==P and not t0(partial(S,2))
        if ind==(2,0,2,0):
            assert t0(partial(S,2))==Bplus
        if ind==(2,0,2,1):
            assert t0(partial(S,2))==Bminus
        for W in [S]+[partial(S,a) for a in range(3)]:
            A,B={},{}
            for (i,j,k),v in t0(W).items():
                target=B if j%2 else A
                power=i+2*h*(j//2)
                target[power]=target.get(power,0)+v
            A={i:v for i,v in A.items() if v}
            B={i:v for i,v in B.items() if v}
            if not A and not B:
                continue
            # Each pair separately admits one of the two roots y=+-x^h.
            signs=[s for s in [-1,1] if A=={i+h:s*v for i,v in B.items()}]
            assert len(signs)==1 and len(B)==1
            pairs.add((signs[0],min(B)))
    # The extra pair indexed by zero imposes y=x^h.
    pairs.add((-1,2*h))
    minimum=min(i+j+h for s,i in pairs for p,j in pairs if s!=p)
    assert minimum==n+(2*n)//3-2
    assert difference(Bplus,Bminus)=={(n-1,0,0):2}
    return n


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(3,259):
        types = check_example(n)
        assert types == {'zero':304, 'P':4, 'Px':12, 'Py':4}
        mixed_sharpness(n)
    for m in range(4,260):
        test_jet_bound(m)
    print("Graph and opposite-root examples passed for 3 <= n <= 258.")
    print("Both diagonal metrics passed for 4 <= m <= 259.")
    print("Checked 331776 components of S and its first derivatives on t=0.")
