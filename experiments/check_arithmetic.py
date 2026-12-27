"""Exact symbolic checks of algebraic identities and numerical threshold inequalities.
This is not a Lean certificate or a proof of the structural graph lemmas.
"""
from fractions import Fraction as F
import sympy as s

n,e,t,D,b=s.symbols('n e t D b', real=True)
x=s.symbols('x', nonnegative=True)
U=(n-2)**2/(8*(n-1)); k=n-e-1
ba=(e*(e+1)/2+k*e-D)/(n-1)
slack=t-(e+1)/2
loss=(e-n/2)**2/(2*(n-1))+slack+D/(n-1)+ba-b
assert s.cancel(U-(b-t)-loss)==0
odd_lhs=1+((e-n/2)**2/2+(k+5)/2)/(n-1)
odd_rhs=s.Rational(5,4)+(s.Rational(17,8)+(e-(n+1)/2)**2/2)/(n-1)
assert s.cancel(odd_lhs-odd_rhs)==0
print('PASS: loss identity and odd-order completed square')

B=s.Rational(5,4)+5/(n-1)
# If a rational difference has positive polynomial numerator and denominator
# when n = 384 + x, x >= 0, the claimed inequality is valid for every n >= 384.
def positive(label, expression):
    a,b=s.fraction(s.cancel(expression.subs(n,384+x)))
    a,b=s.Poly(a,x),s.Poly(b,x)
    if b.LC()<0:a,b=-a,-b
    assert all(z>=0 for z in a.all_coeffs()) and a.eval(0)>0,(label,a)
    assert all(z>=0 for z in b.all_coeffs()) and b.eval(0)>0,(label,b)
    print('PASS:',label)
positive('B < 3/2',s.Rational(3,2)-B)
positive('D <= 1.26n',s.Rational(126,100)*n-B*(n-1))
positive('eccentricity deviation <= sqrt(3n)',3*n-2*B*(n-1))
positive('sqrt(3n) <= n/10',n*n/100-3*n)
positive('leaf distance coefficient >= 0.39',(s.Rational(4,10)*n-1)/(n-1)-s.Rational(39,100))
positive('leaf distance additive term <= 11',11-(2*s.Rational(126,100)+8)*n/(n-1))
positive('far leaf average exceeds B',(s.Rational(39,100)*n/8-11)/6-B)
positive('no additional near leaf for slack one',s.Rational(275,1000)*n-((n-1)/4+5))
positive('even-order alternatives 1,2,4 exceed D=3',(s.Rational(4,10)*n-1)/2-3)
positive('odd-order alternative 1 excluded',s.Rational(4,10)*n-2-((n-1)/4+5))

expected=[(F(1),F(3,2)),(F(5,4),F(33,8)),(F(1),F(3)),(F(5,4),F(21,8)),(F(1),F(3,2)),(F(5,4),F(17,8)),(F(1),F(1)),(F(5,4),F(21,8))]
for r in range(8):
    N=384+r; c=F(N,2) if N%2==0 else F(N+1,2)
    q=min(abs(c-(3+4*j)) for j in range(N//4+1))
    pair=(F(1),1+q*q/2) if N%2==0 else (F(5,4),F(17,8)+q*q/2)
    assert pair==expected[r],(r,pair)
print('PASS: all eight residue-class corrections (period eight by definition)')
