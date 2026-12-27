"""Exact arithmetic screening of n=... for the tightened leaf arguments.
Not graph enumeration; each e and slack value is bounded using the witness loss.
"""
from fractions import Fraction as F
from math import floor

def B_for(n):
 c=F(n+(n%2),2)
 rho=min(abs(c-(3+4*j)) for j in range(n//4+1))
 return (1+F(1,n-1)*(1+rho*rho/2)) if n%2==0 else (F(5,4)+F(1,n-1)*(F(17,8)+rho*rho/2))

def interval_min(n,lo,hi):
 return min(lo*(n-1-lo),hi*(n-1-hi))

def scan(n):
 B=B_for(n)
 e0=min((e for e in range(7,n-4) if (e-3)%4==0),key=lambda e:abs(e-F(n+n%2,2)),default=None)
 if e0 is None or (n-e0-3-n%2)<2: return ['witness']
 bad=[]
 for e in range(1,n):
  k=n-e-1
  for twice_s in range(3):
   if (e+1+twice_s)%2: continue
   if twice_s==0 and e%4!=3: continue
   D=floor((n-1)*(B-F(twice_s,2))-(F(e)-F(n,2))**2/2)
   if D<0: continue
   if e<7:
    bad.append((e,twice_s,D,'e<7'));continue
   if twice_s==2:
    if n%2==0 and (D>3 or k-1<=D or F(k,2)<=D or F(k+5,2)<=D):
     bad.append((e,twice_s,D,'structural alternatives'));continue
    if n%2 and k-1<=D:
     bad.append((e,twice_s,D,'structural alternatives'));continue
    lo=max(1,e-D)
    h=interval_min(n,lo,e)-2*D-4*n-4*k
    # Nonroot leaves at >= lo; if any, at least half the leaves are nonroot.
    if h<=2*(n-1)*B: bad.append((e,twice_s,D,'nonroot leaf'))
   else:
    # In slack zero the forced leaf is p_e, all extras adjacent to path.
    # With half-slack the forced leaf is p_e or adjacent to p_e.
    f=(e*(n-1-e)-2*D-2*k) if twice_s==0 else (interval_min(n,e-1,e)-2*D-2*n-4*k)
    # leaf high or low; <= floor(D/(e-h+1)) low extras, plus root.
    c=2 if twice_s==0 else 4
    for h in range(1,e):
     high=interval_min(n,h,e)-2*D-c*n-c*k
     near=D//(e-h+1)
     if high>(n-1)*B and f>(near+2)*(n-1)*B:break
    else: bad.append((e,twice_s,D,'forced leaf'))
 return bad

if __name__=='__main__':
 for n in range(24,81):
  bad=scan(n)
  print(n, len(bad), bad[:2])
