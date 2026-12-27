"""Deliberately exercise several branches of the low-deficit classification."""
from prior_verify import adjmask, distances, milp_tds
from pathlib import Path
import json

def make(e,m,kind):
    n=e+1;E=[(i,i+1) for i in range(e)];w=e-2;u=e-1
    if kind=='path_triple':
        hubs=(w,e)
    elif kind=='theta_downgraded':
        x,z,q=n,n+1,n+2;n+=3;E += [(x,w),(x,z),(z,e),(x,q),(q,e-4)];hubs=(x,u)
    elif kind in ['two_extras_high','two_extras_downgraded']:
        x,v=n,n+1;n+=2;E += [(w,x),(x,v),(v,e)];hubs=(w,v)
        if kind=='two_extras_downgraded':E += [(e-3,n),(n,v)];n+=1
    else: raise ValueError(kind)
    for _ in range(m):E += [(hubs[0],n),(n,n+1),(n+1,hubs[1])];n+=2
    return adjmask(n,E)

def check(e,m,kind):
    a=make(e,m,kind);n=len(a);k=n-e-1;d=distances(a,0)
    assert [i for i,x in enumerate(a) if x.bit_count()==1]==[0]
    assert max(d)==e
    assert all((a[i]&a[j]).bit_count()<=1 and not ((a[i]>>j&1) and (a[i]&a[j])) for i in range(n) for j in range(i))
    t=milp_tds(a);assert t==(e+3)//2
    D=sum(e-d[i] for i in range(e+1,n))
    expected={'path_triple':k//2,'two_extras_high':k//2,'theta_downgraded':(k+9)//2,'two_extras_downgraded':(k+5)//2}[kind]
    assert D==expected,(kind,e,m,D,expected)
    return {'kind':kind,'n':n,'e':e,'k':k,'D':D,'t':t}
if __name__=='__main__':
    cases=[check(e,m,k) for e in [7,11,15,19,31,51] for m in [1,3,8,20] for k in ['path_triple','two_extras_high','theta_downgraded','two_extras_downgraded']]
    Path(__file__).with_name('classification_results.json').write_text(json.dumps(cases,indent=2));print({'targeted_cases':len(cases),'failures':0})
