import Lean
namespace TotalDomination
/- Integer numerators of all strict analytic threshold inequalities. -/
/-- Original inequality multiplied by 4. -/
theorem loss_below_three_halves (n : Int) (hn : 78 ≤ n) : 0 < (0)*(n*n) + (1)*n + (-21) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((0)*((x+78)*(x+78)) + (1)*(x+78) + (-21)) = ((0)*(x*x) + (1)*x + (57)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms loss_below_three_halves

/-- Original inequality multiplied by 50. -/
theorem slack_zero_e_range (n : Int) (hn : 78 ≤ n) : 0 < (2)*(n*n) + (-125)*n + (-375) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((2)*((x+78)*(x+78)) + (-125)*(x+78) + (-375)) = ((2)*(x*x) + (187)*x + (2043)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms slack_zero_e_range

/-- Original inequality multiplied by 36. -/
theorem slack_half_e_range (n : Int) (hn : 78 ≤ n) : 0 < (1)*(n*n) + (-54)*n + (-306) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((1)*((x+78)*(x+78)) + (-54)*(x+78) + (-306)) = ((1)*(x*x) + (102)*x + (1566)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms slack_half_e_range

/-- Original inequality multiplied by 100. -/
theorem slack_one_e_range (n : Int) (hn : 78 ≤ n) : 0 < (1)*(n*n) + (-50)*n + (-950) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((1)*((x+78)*(x+78)) + (-50)*(x+78) + (-950)) = ((1)*(x*x) + (106)*x + (1234)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms slack_one_e_range

/-- Original inequality multiplied by 20. -/
theorem slack_zero_near_count (n : Int) (hn : 78 ≤ n) : 0 < (0)*(n*n) + (3)*n + (-75) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((0)*((x+78)*(x+78)) + (3)*(x+78) + (-75)) = ((0)*(x*x) + (3)*x + (159)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms slack_zero_near_count

/-- Original inequality multiplied by 12. -/
theorem slack_half_near_count (n : Int) (hn : 78 ≤ n) : 0 < (0)*(n*n) + (1)*n + (-51) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((0)*((x+78)*(x+78)) + (1)*(x+78) + (-51)) = ((0)*(x*x) + (1)*x + (27)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms slack_half_near_count

/-- Original inequality multiplied by 1600. -/
theorem zero_high_endpoint (n : Int) (hn : 78 ≤ n) : 0 < (161)*(n*n) + (-920)*n + (0) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((161)*((x+78)*(x+78)) + (-920)*(x+78) + (0)) = ((161)*(x*x) + (24196)*x + (907764)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms zero_high_endpoint

/-- Original inequality multiplied by 12. -/
theorem half_high_endpoint (n : Int) (hn : 78 ≤ n) : 0 < (1)*(n*n) + (-6)*n + (0) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((1)*((x+78)*(x+78)) + (-6)*(x+78) + (0)) = ((1)*(x*x) + (150)*x + (5616)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms half_high_endpoint

/-- Original inequality multiplied by 900. -/
theorem one_high_endpoint (n : Int) (hn : 78 ≤ n) : 0 < (91)*(n*n) + (-390)*n + (0) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((91)*((x+78)*(x+78)) + (-390)*(x+78) + (0)) = ((91)*(x*x) + (13806)*x + (523224)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms one_high_endpoint

/-- Original inequality multiplied by 320. -/
theorem zero_high_leaf (n : Int) (hn : 78 ≤ n) : 0 < (35)*(n*n) + (-2328)*n + (-3600) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((35)*((x+78)*(x+78)) + (-2328)*(x+78) + (-3600)) = ((35)*(x*x) + (3132)*x + (27756)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms zero_high_leaf

/-- Original inequality multiplied by 100. -/
theorem zero_forced_leaf (n : Int) (hn : 78 ≤ n) : 0 < (21)*(n*n) + (-1585)*n + (-4125) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((21)*((x+78)*(x+78)) + (-1585)*(x+78) + (-4125)) = ((21)*(x*x) + (1691)*x + (9)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms zero_forced_leaf

/-- Original inequality multiplied by 36. -/
theorem half_high_leaf (n : Int) (hn : 78 ≤ n) : 0 < (5)*(n*n) + (-345)*n + (-441) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((5)*((x+78)*(x+78)) + (-345)*(x+78) + (-441)) = ((5)*(x*x) + (435)*x + (3069)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms half_high_leaf

/-- Original inequality multiplied by 9. -/
theorem half_forced_leaf (n : Int) (hn : 78 ≤ n) : 0 < (2)*(n*n) + (-129)*n + (-279) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((2)*((x+78)*(x+78)) + (-129)*(x+78) + (-279)) = ((2)*(x*x) + (183)*x + (1827)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms half_forced_leaf

/-- Original inequality multiplied by 12. -/
theorem one_leaf_level (n : Int) (hn : 78 ≤ n) : 0 < (0)*(n*n) + (1)*n + (-63) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((0)*((x+78)*(x+78)) + (1)*(x+78) + (-63)) = ((0)*(x*x) + (1)*x + (15)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms one_leaf_level

/-- Original inequality multiplied by 180. -/
theorem one_high_leaf (n : Int) (hn : 78 ≤ n) : 0 < (25)*(n*n) + (-1722)*n + (-3060) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((25)*((x+78)*(x+78)) + (-1722)*(x+78) + (-3060)) = ((25)*(x*x) + (2178)*x + (14724)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms one_high_leaf

/-- Original inequality multiplied by 10. -/
theorem even_alt_two_excluded (n : Int) (hn : 78 ≤ n) : 0 < (0)*(n*n) + (2)*n + (-35) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((0)*((x+78)*(x+78)) + (2)*(x+78) + (-35)) = ((0)*(x*x) + (2)*x + (121)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms even_alt_two_excluded

/-- Original inequality multiplied by 20. -/
theorem odd_alt_one_excluded (n : Int) (hn : 78 ≤ n) : 0 < (0)*(n*n) + (3)*n + (-135) := by
  let x : Int := n - 78
  have hx : 0 ≤ x := by omega
  have hxx : 0 ≤ x*x := Int.mul_nonneg hx hx
  have heq : n = x+78 := by omega
  rw [heq]
  have hp : ((0)*((x+78)*(x+78)) + (3)*(x+78) + (-135)) = ((0)*(x*x) + (3)*x + (99)) := by
    simp only [Int.mul_add, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [← Int.mul_assoc]
    omega
  rw [hp]
  omega
#print axioms odd_alt_one_excluded

end TotalDomination
