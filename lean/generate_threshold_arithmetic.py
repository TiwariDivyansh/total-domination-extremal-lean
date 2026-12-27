"""Generate a Lean kernel-checkable collection of integer polynomial inequalities
for the analytic n>=78 proof. No graph hypothesis is hidden in these checks.
"""
from pathlib import Path
import sympy as s
n,x=s.symbols("n x", integer=True)
R=s.Rational
A=R(5,4)*(n-1)+5
A0=A; Ahalf=A-(n-1)/2; A1=A-(n-1)
items={
"loss_below_three_halves": R(3,2)*(n-1)-A,
"slack_zero_e_range":n*n/25-2*A0,
"slack_half_e_range":n*n/36-2*Ahalf,
"slack_one_e_range":n*n/100-2*A1,
"slack_zero_near_count":R(7,5)*n-A0,
"slack_half_near_count":R(5,6)*n-Ahalf,
"zero_high_endpoint": R(7,10)*n*(R(3,10)*n-1)-R(1,8)*n*(R(7,8)*n-1),
"half_high_endpoint": R(2,3)*n*(R(1,3)*n-1)-R(1,6)*n*(R(5,6)*n-1),
"one_high_endpoint": R(3,5)*n*(R(2,5)*n-1)-R(1,6)*n*(R(5,6)*n-1),
"zero_high_leaf":R(7,64)*n*n-n/8-2*A0-R(17,5)*n-A,
"zero_forced_leaf":R(21,100)*n*n-R(7,10)*n-2*A0-R(7,5)*n-9*A,
"half_high_leaf":R(5,36)*n*n-n/6-2*Ahalf-R(20,3)*n-A,
"half_forced_leaf":R(2,9)*n*n-R(2,3)*n-2*Ahalf-R(14,3)*n-6*A,
"one_leaf_level":n/4-R(21,4)-n/6,
"one_high_leaf":R(5,36)*n*n-n/6-2*A1-R(32,5)*n-2*A,
"even_alt_two_excluded":(R(2,5)*n-1)/2-3,
"odd_alt_one_excluded":R(2,5)*n-2-A1,
}
def expr(p,var):
 # coefficients outside monomials; explicit parenthesization 
 a,b,c=(p.coeff_monomial(v) for v in [var**2,var,1])
 return f"({int(a)})*({var}*{var}) + ({int(b)})*{var} + ({int(c)})"
out=["import Lean","namespace TotalDomination","/- Integer numerators of all strict analytic threshold inequalities. -/"]
for name,raw in items.items():
 p=s.Poly(raw,n)
 mul=s.ilcm(*[v.q for v in p.all_coeffs()])
 p=s.Poly(p.as_expr()*mul,n)
 shifted=s.Poly(p.as_expr().subs(n,x+78),x)
 assert shifted.eval(0)>0 and all(c>=0 for c in shifted.all_coeffs()),(name,shifted)
 out += [f"/-- Original inequality multiplied by {mul}. -/",
         f"theorem {name} (n : Int) (hn : 78 ≤ n) : 0 < {expr(p,n)} := by",
         "  let x : Int := n - 78",
         "  have hx : 0 ≤ x := by omega",
         "  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx",
         "  have heq : n = x+78 := by omega",
         "  rw [heq]",
         f"  have hp : ({expr(p,n).replace('n','(x+78)')}) = ({expr(shifted,x)}) := by",
         "    simp only [Int.mul_add, Int.add_mul]",
         "    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]",
         "    try simp only [← Int.mul_assoc]",
         "    omega",
         "  rw [hp]",
         "  omega", f"#print axioms {name}", ""]
 print(f"PASS {name}: scaled by {mul}, shifted numerator {shifted.as_expr()}")
out+=["end TotalDomination",""]
Path(__file__).with_name("ThresholdArithmetic.lean").write_text("\n".join(out))
