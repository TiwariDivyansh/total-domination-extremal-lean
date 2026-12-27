from fractions import Fraction as F
from prior_verify import adjmask, distances, milp_tds, gap_bound

def odd_graph(e,m):
    assert e>=7 and e%4==3 and m>=1
    E=[(i,i+1) for i in range(e)]; x,v,y=e+1,e+2,e+3
    E += [(e-3,x),(x,v),(v,e-1),(x,y),(y,e)]
    n=e+4
    for _ in range(m):
        E += [(x,n),(n,n+1),(n+1,e-1)]; n+=2
    return adjmask(n,E)

def check(e,m):
    a=odd_graph(e,m); n=len(a); k=n-e-1
    assert all((a[i]&a[j]).bit_count()<=1 and not ((a[i]>>j&1) and (a[i]&a[j])) for i in range(n) for j in range(i))
    assert [i for i,x in enumerate(a) if x.bit_count()==1]==[0]
    d=distances(a,0); assert max(d)==e
    t=milp_tds(a); assert t==(e+3)//2
    D=sum(e-d[i] for i in range(e+1,n)); assert D==(k+5)//2
    b=F(sum(d),n-1); assert gap_bound(n)-(b-t)==F(5,4)+(F(17,8)+(F(e)-F(n+1,2))**2/2)/(n-1)
    return n,t,D,str(b-t)
if __name__=='__main__':
    import json
    cs=[check(e,m) for e in [7,11,15,19,31,51,99] for m in [1,2,5,10,24]]
    print(json.dumps(cs,indent=2))
