"""Exact witness checks. MILP is an additional test, not the proof."""
from fractions import Fraction as F
from pathlib import Path
import json
from prior_verify import adjmask, distances, milp_tds, gap_bound
from new_witness import odd_graph

def even_graph(e,m):
    assert e%4==3 and m>=1
    E=[(i,i+1) for i in range(e)]; x,z=e+1,e+2
    E += [(x,e-2),(x,z),(z,e)]; n=e+3
    for _ in range(m): E += [(x,n),(n,n+1),(n+1,e-1)]; n+=2
    return adjmask(n,E)

def nearest3(c):
    q=(c-3)//4
    return min([4*q+3,4*q+7],key=lambda e:(abs(F(e)-c),e))

def claimed(n):
    c=F(n,2) if n%2==0 else F(n+1,2)
    e=nearest3(c)
    if n%2==0:
        loss=1+(1+(F(e)-c)**2/2)/(n-1)
    else:
        loss=F(5,4)+(F(17,8)+(F(e)-c)**2/2)/(n-1)
    return e,gap_bound(n)-loss

def check(n,solve=False):
    e,g=claimed(n); m=(n-e-(3 if n%2==0 else 4))//2
    a=even_graph(e,m) if n%2==0 else odd_graph(e,m)
    assert len(a)==n
    assert [i for i,x in enumerate(a) if x.bit_count()==1]==[0]
    # Girth check: no common neighbor for adjacent vertices, at most one for every pair.
    for i in range(n):
        for j in range(i):
            c=(a[i]&a[j]).bit_count()
            assert c<=1 and not (c and a[i]>>j&1)
    d=distances(a,0); assert max(d)==e and min(d)==0
    S=sum(1<<i for i in range(e+1) if i%4 in (1,2)) if n%2==0 else sum(1<<i for i in range(e-3) if i%4 in (1,2)) | (1<<(e-1))
    S|=1<<(e+1)
    if n%2: S|=1<<(e+2)
    t=S.bit_count();assert t==(e+3)//2 and all(x&S for x in a)
    # Exact lower certificate: s >= 0, and because e is odd, the only smaller t is s=0.
    # The forced on-path alternating pairs at s=0 leave at least one vertex undominated.
    zero=sum(1<<i for i in range(e+1) if i%4 in (1,2))
    assert zero.bit_count()==(e+1)//2 and any(x&zero==0 for x in a)
    if solve: assert milp_tds(a)==t
    b=F(sum(d),n-1);assert b-t==g
    return {'n':n,'e':e,'k':n-e-1,'t':t,'D':sum(e-d[i] for i in range(e+1,n)),'gap':str(g),'milp':solve}

def main():
    rows=[]
    for n in range(24,144): rows.append(check(n,True))
    for n in list(range(384,400))+list(range(1024,1040)):rows.append(check(n))
    for n in range(384,20001):
        e,g=claimed(n);m=(n-e-(3 if n%2==0 else 4))//2
        assert e%4==3 and m>=1 and n==e+2*m+(3 if n%2==0 else 4)
        k=n-e-1; D=1 if n%2==0 else (k+5)//2
        assert g==gap_bound(n)-1-(F((2*e-n)**2,8)+D)/(n-1)
        assert gap_bound(n)-g<=F(5,4)+F(5,n-1)
    out={'graph_witnesses':len(rows),'milp_verified':sum(x['milp'] for x in rows),'formula_orders':20001-384,'rows':rows}
    Path(__file__).with_name('final_checks.json').write_text(json.dumps(out,indent=2));print({k:v for k,v in out.items() if k!='rows'})
if __name__=='__main__': main()
