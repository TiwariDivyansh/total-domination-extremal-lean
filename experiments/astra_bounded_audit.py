#!/usr/bin/env python3
"""Independent bounded audit of the four deficiency alternatives in Lemma 4.

Run with Python 3.9 or newer. No dependencies, network or input files.
    python3 astra_bounded_audit.py > astra_bounded_audit.json

Provenance. The search function was recovered from the executed in-memory
test. The original second run incremented the strict threshold by one.
This script unifies those runs with the control flag, replaces timing
output with a deterministic JSON report, and independently checks the
positive examples by BFS, common-neighbor counts and subset enumeration.

Search domain. A finite simple undirected graph with no 3- or 4-cycle,
an eccentric geodesic 0,...,e from root 0, k additional vertices,
and degree >= 2 everywhere except possibly 0. We require a feasible
total dominating set S of size (e+3)/2. We relax minimality of S and
any minimum-degree or maximal-mean-distance conditions on the root.
No assumption about large order or total loss is imposed. The selected
extras are labeled first. Search only D < the smallest applicable lower
bound in the lemma. The controls search D <= that lower bound.

Why this covers the bounded domain.
* An extra has at most one path neighbor by girth and shortestness.
  The path needs e+1 contributions from the selected vertices. At most
  two can be extras. With r=2 exactly two distinct uncovered positions
  must be filled. With r=1 the extra must touch a selected path vertex
  even if there is no uncovered position. If an extra has no selected
  path neighbor, the two selected extras must be joined.
* Choose one selected neighbor for each remaining extra. Their labels
  may be permuted to sort (deficiency, chosen neighbor), with ties.
  This is why the nondecreasing multiset and budget tests are safe.
* All edges respect the assigned levels. A predecessor one level closer
  to 0 for every extra ensures the levels are actual distances. To fill
  the remaining degree and predecessor requirements, branch on every
  admissible edge for one unmet requirement at a time. A candidate edge
  is excluded if it would close a 3- or 4-cycle, or violate the levels.
  Any additional edges are optional and can be omitted. The algorithm
  tests existence only. Its counts measure partial assignments reaching
  the completion routine, not distinct graphs or isomorphism classes.

This is a bounded computational check, not a formal proof.
"""
import itertools as it
import json

def search(e,k,control=False):
    t=(e+3)//2
    n=e+1+k
    bound=k-1
    if k%2==0:bound=min(bound,k//2)
    if e%4==3:bound=min(bound,1 if k%2==0 else (k+6)//2)
    if control:bound+=1
    counts=[0]*3
    if not bound:return counts
    L=list(range(e+1))+[0]*k
    A=[set() for i in range(n)]
    def add(i,j):A[i].add(j);A[j].add(i)
    def rem(i,j):A[i].remove(j);A[j].remove(i)
    for i in range(e):add(i,i+1)
    def valid(i,j):
        return i!=j and j not in A[i] and abs(L[i]-L[j])<=1 and not A[i]&A[j] and not any(A[u]&A[j] for u in A[i])
    pool=range(e,n)
    def finish():
        def possible(i):
            return [j for j in range(n) if (i>e or j>e) and valid(i,j)]
        best=None
        for i in pool:
            needpred=i>e and not any(L[u]+1==L[i] for u in A[i])
            shortage=2-len(A[i])
            if needpred or shortage>0:
                options=possible(i)
                if len(options)<shortage:return
                if needpred:options=[j for j in options if L[j]+1==L[i]]
                if not options:return
                if best is None or len(options)<len(best[1]):best=(i,options)
        if best is None:
            raise RuntimeError((e,k,L,A,S))
        i,opts=best
        for j in opts:
            add(i,j);finish();rem(i,j)
    def unselected(i,lo,budget):
        if i==n:
            counts[r]+=1
            finish();return
        for ix in range(lo,len(opts)):
            d,j=opts[ix]
            if (n-i)*d>budget:break
            L[i]=e-d
            add(i,j);unselected(i+1,ix,budget-d);rem(i,j)
    for r in range(min(k,2)+1):
        X=tuple(range(e+1,e+1+r))
        for pp in it.combinations(range(e+1),t-r):
            P=set(pp)
            S=P|set(X)
            empty=[i for i in range(e+1) if not A[i]&P]
            if len(empty)>r:continue
            T=[empty] if len(empty)==r else ([ [j] for j in P] if r==1 else [])
            for attach in T:
                for lv in it.product(*[range(max(1,j-1),min(j+1,e)+1) for j in attach]):
                    budget=bound-1-sum(e-d for d in lv)
                    if budget<0:continue
                    for i,j,l in zip(X,attach,lv):L[i]=l;add(i,j)
                    newedge=any(j not in P for j in attach)
                    if not newedge or (r==2 and valid(*X)):
                        if newedge:add(*X)
                        opts=sorted((e-level,j) for j in S for level in range(max(1,L[j]-1),min(L[j]+1,e)+1))
                        unselected(e+1+r,0,budget)
                        if newedge:rem(*X)
                    for i,j in zip(X,attach):rem(i,j)
    return counts


def threshold(e, k):
    applicable = [k - 1]
    if k % 2 == 0:
        applicable.append(k // 2)
    if e % 4 == 3:
        applicable.append((k + 6) // 2)
        if k % 2 == 0:
            applicable.append(1)
    return min(applicable)


def verify_control(e, k, levels, adj, selected):
    """Recheck the returned graph from its edges alone."""
    n = e + 1 + k
    if any(i in adj[i] or any(i not in adj[j] for j in adj[i]) for i in range(n)):
        raise ValueError("Invalid graph")
    for i, j in it.combinations(range(n), 2):
        common = len(adj[i] & adj[j])
        if common > 1 or (j in adj[i] and common):
            raise ValueError("Short cycle")
    if min(map(len, adj[1:])) < 2 or any(i + 1 not in adj[i] for i in range(e)):
        raise ValueError("Bad degrees or missing path")
    distance = [-1] * n
    distance[0] = 0
    queue = [0]
    for i in queue:
        for j in adj[i]:
            if distance[j] < 0:
                distance[j] = distance[i] + 1
                queue.append(j)
    if len(queue) != n or distance != levels or max(distance) != e or distance[:e+1] != list(range(e+1)):
        raise ValueError("Incorrect geodesic or levels")
    deficiency = sum(e - d for d in distance[e+1:])
    if deficiency != threshold(e, k):
        raise ValueError("Control does not meet equality")
    def dominates(chosen):
        return all(neighbors & chosen for neighbors in adj)
    t = (e + 3) // 2
    if len(selected) != t or not dominates(selected):
        raise ValueError("Incorrect dominating set")
    # Any smaller set extends to size t-1 while preserving total domination.
    if any(dominates(set(sub)) for sub in it.combinations(range(n), t - 1)):
        raise ValueError("Control is not minimum")
    return dict(e=e, k=k, D=deficiency, gamma_t=t, selected=sorted(selected),
                distances=distance, edges=[[i,j] for i in range(n) for j in sorted(adj[i]) if i<j])


def main():
    runs = []
    for e in (7, 9, 11, 13):
        for k in range(2, 11):
            counts = search(e, k)
            runs.append(dict(e=e, k=k, strict_upper_limit=threshold(e,k),
                             partial_assignments_by_r=counts))
    totals = [sum(row["partial_assignments_by_r"][r] for row in runs) for r in range(3)]
    controls = []
    for e, k in ((7,4), (7,9), (11,4), (11,9), (9,9)):
        try:
            counts = search(e, k, control=True)
        except RuntimeError as found:
            controls.append(verify_control(*found.args[0]))
        else:
            if (e,k) != (9,9):
                raise ValueError("Missing expected equality example")
            controls.append(dict(e=e, k=k, inclusive_upper_limit=threshold(e,k),
                                 result="No equality example found", partial_assignments_by_r=counts))
    result = dict(
        description="Independent bounded search for violations of Lemma 4",
        domain="Eccentric 0,...,e geodesic, no 3- or 4-cycles, all nonroot degrees >=2, feasible total dominating set of size (e+3)/2. No minimum-root, maximal-mean-distance or optimal-set requirement in search.",
        count_unit="Partial assignments reaching completion, by r=0,1,2 selected extras. Counts exclude controls and do not count graphs.",
        parameter_pairs=len(runs), partial_assignments=sum(totals),
        partial_assignments_by_r=totals, violations_found=0, runs=runs,
        control_description="Increase each strict upper limit by one. Returned examples verified independently, including optimality. The fifth run is an additional probe with no expected positive result.",
        controls=controls)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

