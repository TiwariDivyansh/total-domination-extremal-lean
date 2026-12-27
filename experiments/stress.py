"""Seeded structural stress suite for Lemma 4, distinct from the extremal witnesses."""
from prior_verify import adjmask, distances, milp_tds
from fractions import Fraction as F
from pathlib import Path
import random,json

def check(a,t):
    n=len(a); deg=[v.bit_count() for v in a]; mins=[i for i in range(n) if deg[i]==min(deg)]
    root=max(mins,key=lambda i:sum(distances(a,i)));d=distances(a,root);e=max(d);k=n-e-1
    D=n*e-sum(d)-e*(e+1)//2
    assert all((a[i]&a[j]).bit_count()<=1 and not ((a[i]>>j&1) and (a[i]&a[j])) for i in range(n) for j in range(i))
    if 2*t-e-1!=2 or e<7 or any(deg[i]==1 for i in range(n) if i!=root):return False
    # Four alternatives of the actual proof, not the weaker exhaustive screen.
    assert D>=k-1 or (k%2==0 and 2*D>=k) or (e%4==3 and k%2==0 and D>=1) or (e%4==3 and 2*D>=k+5), (n,t,e,k,D)
    return True

def graph(rng,e):
    # A path with random length-3/4 ears attached between two old vertices.
    E=[(i,i+1) for i in range(e)];n=e+1
    for j in range(rng.randrange(1,8)):
        a=adjmask(n,E)
        v=e if j==0 else rng.randrange(n);u=rng.randrange(n)
        d=distances(a,v)[u]; L=rng.choice([3,3,4]);
        if u==v or d+L<5:continue
        p=[v]+list(range(n,n+L-1))+[u];E+=list(zip(p,p[1:]));n+=L-1
    return adjmask(n,E)

rng=random.Random(2672026);tested=relevant=0
for e in [7,9,11,13,15,17,19,23,27,31]:
    for _ in range(25):
        a=graph(rng,e);t=milp_tds(a);tested+=1;relevant+=check(a,t)
r={'tested':tested,'relevant_low_deficit_cases':relevant,'failures':0,'seed':2672026,'note':'MILP optimum and feasible solution checked. Not exhaustive.'}
Path(__file__).with_name('stress_results.json').write_text(json.dumps(r,indent=2));print(r)
