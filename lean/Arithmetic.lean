import Lean

namespace TotalDomination

/-- Loss identity, cleared of denominators by multiplying by 8(n-1).
    The first bracket is twice the distance sum from the root. -/
theorem loss_identity_scaled (n e t D : Int) :
    (n-2)*(n-2) - 4*(e*(e+1)+2*(n-e-1)*e-2*D) + 8*(n-1)*t =
    (2*e-n)*(2*e-n) + 4*(n-1)*(2*t-e-1) + 8*D := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  simp only [← Int.mul_assoc]
  omega

/-- Odd parity correction, multiplied by eight. -/
theorem odd_square_scaled (n e : Int) :
    (2*e-n)*(2*e-n) + 4*(n-e-1+5) =
    2*(n-1) + 17 + (2*e-n-1)*(2*e-n-1) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  simp only [← Int.mul_assoc]
  omega

#print axioms loss_identity_scaled
#print axioms odd_square_scaled
end TotalDomination
