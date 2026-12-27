"""Independent second-pass verification of graph domination research.
All distance and bound comparisons are exact integers/Fractions.
Exhaustive labelled graphs on 2..6 vertices use bitset enumeration.
Larger explicit witnesses and seeded random graphs use SciPy/HiGHS MILP.
Solver optimum is a computational check, not an independently formalized proof.
"""
import itertools
import json
import random
from pathlib import Path
from fractions import Fraction
from collections import Counter
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
import numpy as np

def adjmask(n, edges):
    a = [0]*n
    for u,v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v and not a[u] >> v & 1
        a[u] |= 1<<v; a[v] |= 1<<u
    return a

def distances(a, root):
    n=len(a); ds=[-1]*n; ds[root]=0
    visited=front=1<<root; d=0
    while front:
        new=0; tmp=front
        while tmp:
            bit=tmp & -tmp; tmp-=bit
            new |= a[bit.bit_length()-1]
        new &= ~visited; d+=1; tmp=new
        while tmp:
            bit=tmp & -tmp; tmp-=bit
            ds[bit.bit_length()-1]=d
        visited |= new; front=new
    return ds

def exhaustive_tds(a):
    for k in range(2,len(a)+1):
        for S in itertools.combinations(range(len(a)),k):
            mask=sum(1<<v for v in S)
            if all(x&mask for x in a): return k
    raise RuntimeError("no total dominating set")
    
def milp_tds(a):
    n=len(a)
    row=[];col=[]
    for i,v in enumerate(a):
        while v:
            bit=v&-v;v-=bit;row.append(i);col.append(bit.bit_length()-1)
    A=csr_matrix((np.ones(len(row)),(row,col)),shape=(n,n))
    result=milp(np.ones(n), integrality=np.ones(n), bounds=Bounds(0,1),
                constraints=LinearConstraint(A,np.ones(n),np.full(n,np.inf)),
                options={'time_limit':20.0,'mip_rel_gap':0.0})
    assert result.success and result.status==0, result.message
    S=[i for i,x in enumerate(result.x) if x>0.5]
    mask=sum(1<<v for v in S)
    assert all(x&mask for x in a)
    assert abs(len(S)-result.fun)<1e-7
    return len(S)

def ceil(q): return -(-q.numerator//q.denominator)

def bound(n,t,e=None):
    h=min(n-1,2*t-1-(t%2))
    return Fraction(h)-Fraction(h*(h-1),2*(n-1))

def gap_bound(n): return Fraction((n-2)**2,8*(n-1))

def exact_general_gap(n):
    assert n>=6
    e0=min(range(3,n-1,4), key=lambda e:abs(2*e-n))
    return gap_bound(n)-Fraction((2*e0-n)**2,8*(n-1)), e0

def broom(n,e,clique=False):
    # Path 0,...,e-1; all remaining vertices adjacent to hub e-1.
    # Last layer is isolate-free: a path, or a clique.
    E=[(i,i+1) for i in range(e-1)]
    E += [(e-1,i) for i in range(e,n)]
    E += list(itertools.combinations(range(e,n),2)) if clique else [(i,i+1) for i in range(e,n-1)]
    return E

def verify_bounds(a,t,all_vertices=True):
    n=len(a);D=[distances(a,v) for v in range(n)]
    assert all(min(d)==0 for d in D)
    deg=[x.bit_count() for x in a]; delta=min(deg)
    mins=[v for v,x in enumerate(deg) if x==delta]
    e=max(max(d) for d in D)
    b=Fraction(sum(sum(D[v]) for v in mins),len(mins)*(n-1))
    rem=Fraction(max(map(sum,D)),n-1)
    assert e<=2*t-1-(t%2)
    assert b<=rem<=bound(n,t)
    assert rem-t<=gap_bound(n)
    if n>=6: assert b-t<=exact_general_gap(n)[0]
    return b,rem,e

def theta(m,L):
    # vertices u,v,w = 0,1,2; paths u-x_i-y_i-v plus u-w-v.
    assert m>=3 and L>=1
    E=[(0,2),(1,2)]
    for i in range(m): 
        x=3+2*i; y=x+1
        E.extend([(0,x),(x,y),(y,1)])
    N=2*m+3
    E += [(2 if i==0 else N+i-1, N+i) for i in range(L)]
    return N+L,E

def theta_formula(m,L):
    n=2*m+3+L
    t=3+L//2+(L%4==3)
    e=L+2
    b=Fraction(e)-Fraction(e*(e-1),2*(n-1))-Fraction(1,n-1)
    return n,t,b,e

def subdivided(k,L):
    E=[];v=k
    for i,j in itertools.combinations(range(k),2):
        E.extend([(i,v),(j,v)]);v+=1
    N=v
    E += [(0 if i==0 else N+i-1,N+i) for i in range(L)]
    return N+L,E

def is_girth_five(a):
    # No triangle, no C4; at least one 5-cycle.
    for u in range(len(a)):
        for v in range(u+1,len(a)):
            shared=(a[u]&a[v]).bit_count()
            if a[u]>>v&1 and shared: return False
            if shared>1: return False
    # For theta construction, known cycle 0-2-1-4-3-0.
    return all(a[u]>>v&1 for u,v in [(0,2),(2,1),(1,4),(4,3),(3,0)])

def main():
    by_order={}; exact_n6_max=None; n6_attainers=0
    for n in range(2,7):
        pairs=list(itertools.combinations(range(n),2)); count=0; checked=0
        for mask in range(1<<len(pairs)):
            if mask.bit_count()<n-1: continue
            E=[pair for j,pair in enumerate(pairs) if mask>>j&1]
            a=adjmask(n,E)
            if min(distances(a,0))<0: continue
            count+=1
            t=exhaustive_tds(a);bb,_,_=verify_bounds(a,t);checked+=1
            if n==6:
                g=bb-t
                if exact_n6_max is None or g>exact_n6_max:
                    exact_n6_max=g;n6_attainers=1
                elif g==exact_n6_max:n6_attainers+=1
        by_order[n]={'connected_labelled_graphs':count,'all_bounds_passed':checked}
        print('exhaustive n=',n, count,flush=True)
    assert exact_n6_max==exact_general_gap(6)[0]
    broom_rows=[]
    for n in range(6,101):
        goal,e=exact_general_gap(n)
        for clique in (False,True):
            E=broom(n,e,clique);a=adjmask(n,E);t=milp_tds(a)
            b,rem,_=verify_bounds(a,t)
            assert t==(e+1)//2 and b-t==goal
            assert [v for v,x in enumerate(a) if x.bit_count()==1]==[0]
            broom_rows.append({'n':n,'path_e':e,'clique':clique,'gamma_t':t,'b':str(b),'gap':str(goal)})
    fixed_t_rows=[]
    for t in range(2,21):
        e=2*t-1-(t%2)
        for n in (e+1,e+2,e+7):
            a=adjmask(n,broom(n,e)); found=milp_tds(a)
            b,rem,_=verify_bounds(a,found)
            assert found==t and b==bound(n,t)
            fixed_t_rows.append({'n':n,'gamma_t':t,'b':str(b),'e':e})
    rng=random.Random(20261225)
    random_rows=[]
    for j in range(120):
        n=rng.randint(7,25)
        E={(rng.randrange(i),i) for i in range(1,n)}
        p=rng.uniform(.04,.65)
        E|={(u,v) for u,v in itertools.combinations(range(n),2) if rng.random()<p}
        a=adjmask(n,sorted(E));t=milp_tds(a);b,rem,e=verify_bounds(a,t)
        random_rows.append({'n':n,'edges':len(E),'gamma_t':t,'b':str(b),'remoteness':str(rem),'diameter':e})
    theta_rows=[]
    for m in (3,4,6,10,20,50):
        for L in range(1,17):
            n,E=theta(m,L);a=adjmask(n,E)
            assert is_girth_five(a)
            assert [v for v,x in enumerate(a) if x.bit_count()==1]==[n-1]
            _,t_expected,b_expected,e_expected=theta_formula(m,L)
            t=milp_tds(a)
            b,rem,e=verify_bounds(a,t)
            assert t==t_expected and b==b_expected
            assert max(distances(a,n-1))==e_expected
            if n<=19: assert t==exhaustive_tds(a)
            theta_rows.append({'m':m,'L':L,'n':n,'gamma_t':t,'b':str(b),'gap':str(b-t),
                               'distance_to_universal_gap_bound':str(gap_bound(n)-(b-t)),
                               'girth':5})
    old_rows=[]
    for k,L in [(4,8),(6,48),(8,44),(10,80),(16,136)]:
        n,E=subdivided(k,L);a=adjmask(n,E); t=milp_tds(a)
        b,rem,e=verify_bounds(a,t)
        N=k*(k+1)//2
        assert t==3*k//2-1+L//2
        assert b==Fraction(L*(L-1)//2+N*L+3*k*(k-1)//2,n-1)
        old_rows.append({'k':k,'L':L,'n':n,'gamma_t':t,'b':str(b)})
    prior_edges=[(0,7),(0,12),(1,8),(1,12),(2,9),(2,12),(3,10),(3,11),
       (4,10),(4,13),(5,11),(6,12),(6,13),(7,13),(8,13),(9,13)]
    a=adjmask(14,prior_edges);t=exhaustive_tds(a);b,rem,e=verify_bounds(a,t)
    assert t==5 and b==Fraction(67,13)
    # The formula-only near-optimal examples, all sizes 24..10000.
    finite=[]
    for n in range(24,10001):
        res=0 if n%2 else 1
        # n=2m+3+L; L ≡ 0 mod 4 if n odd, 1 mod 4 if n even.
        L=res+4*round((Fraction(n,2)-2-res)/4)
        m=(n-L-3)//2
        assert n==2*m+3+L and L>=1 and m>=3
        _,t,b,e=theta_formula(m,L)
        d=gap_bound(n)-(b-t)
        assert d>=0 and d<=Fraction(3,2)+Fraction(3,n-1)
        if n in (24,50,100,200,500,1000,2000,5000,10000):
            finite.append({'n':n,'m':m,'L':L,'gamma_t':t,'b':str(b),'gap':float(b-t),
                           'gap_per_n':float((b-t)/n),'distance_from_bound':float(d)})
    output={
      'exhaustive_labelled_by_order':by_order,
      'exhaustive_connected_total':sum(x['connected_labelled_graphs'] for x in by_order.values()),
      'n6_exact_max':{'value':str(exact_n6_max),'labelled_attainers':n6_attainers},
      'general_extremal_broom_milp_checks':broom_rows,
      'fixed_t_broom_milp_checks':fixed_t_rows,
      'random_graph_milp_checks':random_rows,
      'theta_family_milp_checks':theta_rows,
      'old_family_milp_checks':old_rows,
      'prior_14_vertex_independently_reproduced':{'gamma_t':5,'b':'67/13'},
      'all_integer_orders_formula_checked':{'first':24,'last':10000,'count':10000-24+1},
      'near_optimal_family_samples':finite,
      'limitations':'Exhaustive only for all labelled graphs on n=2..6. MILP solver-reported optimality is cross-check, not a formal proof. Large-order checks are evaluated formulas, not constructed graphs.'
    }
    Path(__file__).with_name('verification_results.json').write_text(json.dumps(output,indent=2)+'\n')
    print('all checks passed',json.dumps({k:v for k,v in output.items() if k not in ('general_extremal_broom_milp_checks','fixed_t_broom_milp_checks','random_graph_milp_checks','theta_family_milp_checks','old_family_milp_checks')},indent=2),flush=True)
if __name__=='__main__':main()
