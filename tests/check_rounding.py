#!/usr/bin/env python3
"""Independent exact tests for finite receiver-interference phase algebra."""
from fractions import Fraction as F
from random import Random
from math import prod


def members(intervals, t):
    """Intervals have rational endpoints; count crossings of t+integer."""
    out=[]
    for group,i,a,b in intervals:
        k=(a-t).__ceil__()
        if t+k < b:
            out.append((group,i))
    return out


def systematic(weights):
    L=F(0)
    intervals=[]
    for group,row in enumerate(weights):
        assert sum(row)<=1
        for i,p in enumerate(row):
            intervals.append((group,i,L,L+p))
            L+=p
    assert L>=1
    J=sorted({F(0),F(1)}|{x%1 for _,_,a,b in intervals for x in (a,b)})
    q={}
    for a,b in zip(J,J[1:]):
        z=tuple(members(intervals,(a+b)/2))
        assert len({g for g,_ in z})==len(z) and L//1<=len(z)<=L.__ceil__()
        q[z]=q.get(z,F(0))+b-a
    for g,row in enumerate(weights):
        for i,w in enumerate(row):
            assert sum(p for z,p in q.items() if (g,i) in z)==w
    return q


def potential(options,m,k,q,current):
    """Independent finite hub choices; untouched and weighted-load expectation."""
    loss=F(0)
    for c in range(m):
        loss+=prod(sum(p for S,ell,p in R if c not in S) for R in options)
    ew=sum(current[w]*prod(sum(p*(1+F(ell[w],k+1)) for S,ell,p in R)
                            for R in options) for w in range(q))
    return loss/m+ew/(32*sum(current))


def test():
    rng=Random(601)
    laws=0
    for _ in range(600):
        groups=rng.randrange(1,8)
        rows=[]
        for _ in range(groups):
            cuts=sorted([0]+[rng.randint(0,20) for _ in range(4)])
            rows.append([F(b-a,20) for a,b in zip(cuts,cuts[1:])])
        if sum(map(sum,rows))<1:
            continue
        laws+=len(systematic(rows))
    states=0
    for m in range(2,9):
        for _ in range(40):
            q=m; k=m
            # A mixture of rooted path choices. Charges are arbitrary within
            # tested caps; here receiver incidence is a cyclic permutation.
            options=[]
            for h in range(m):
                rows=[]
                for shift in range(1,m):
                    dest=(h+shift)%m
                    cover=frozenset((h,dest))
                    charge=tuple(int(w==h)+int(w==dest) for w in range(q))
                    rows.append((cover,charge,F(1,m-1)))
                options.append(rows)
            current=[F(rng.randint(1,100),rng.randint(1,100)) for _ in range(q)]
            parent=potential(options,m,k,q,current)
            assert parent<=F(3,4)
            for h,R in enumerate(options):
                children=[potential(options[:h]+[[(S,ell,F(1))]]+options[h+1:],m,k,q,current)
                          for S,ell,p in R]
                assert sum(p*v for (_,_,p),v in zip(R,children))==parent
                i=min(range(len(R)),key=lambda i:children[i])
                assert children[i]<=parent
                S,ell,_=R[i]
                options[h]=[(S,ell,F(1))]
                parent=children[i]
                states+=1
            untouched=m-len(set.union(*(set(R[0][0]) for R in options)))
            assert 4*untouched<=3*m
    for K in range(1,50):
        for ell in range(K+1):
            assert (1+F(ell,K))**K>=2**ell
    assert 2*7**6<8**6
    print(f'{laws:,} systematic outcomes; {states:,} exact conditional choices; '
          'deterministic potential and charge checks passed.')


if __name__=='__main__':
    test()
