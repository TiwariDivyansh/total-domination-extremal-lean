import FiniteComplete
import ThresholdArithmetic
namespace TotalDomination

theorem int_sq_nonneg (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem int_square_strict_bounds (x y : Int) (hy : 0≤y) (h : x*x<y*y) : -y<x ∧ x<y := by
  constructor
  · by_cases hh : -y<x
    · exact hh
    · have hm := Int.mul_nonneg (show 0≤-x-y by omega) (show 0≤-x+y by omega)
      have he : (-x-y)*(-x+y)=x*x-y*y := by
        simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul]
        rw [Int.mul_comm y x]
        omega
      rw [he] at hm
      omega
  · by_cases hh : x<y
    · exact hh
    · have hm := Int.mul_nonneg (show 0≤x-y by omega) (show 0≤x+y by omega)
      have he : (x-y)*(x+y)=x*x-y*y := by
        simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul]
        rw [Int.mul_comm y x]
        omega
      rw [he] at hm
      omega

theorem bound8_large_budget (N : Nat) :
    bound8 N≤10*((N : Int)-1)+40 ∧
    (N%2=0 → bound8 N≤8*((N : Int)-1)+24) := by
  have hr : N%8=0 ∨ N%8=1 ∨ N%8=2 ∨ N%8=3 ∨ N%8=4 ∨ N%8=5 ∨ N%8=6 ∨ N%8=7 := by omega
  by_cases hp : N%2=0 <;> rcases hr with h|h|h|h|h|h|h|h <;> simp [bound8,hp,h] <;> omega

theorem large_e_range_zero (n e D : Int) (hn : 78≤n) (hD : 0≤D)
    (h : (2*e-n)*(2*e-n)+8*D≤10*(n-1)+40) : 3*n≤10*e ∧ 10*e≤7*n := by
  have ht := slack_zero_e_range n hn
  have hs : (5*(2*e-n))*(5*(2*e-n)) < (2*n)*(2*n) := by
    have hx : (5*(2*e-n))*(5*(2*e-n))=25*((2*e-n)*(2*e-n)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rfl
    have hy : (2*n)*(2*n)=4*(n*n) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rfl
    rw [hx,hy]
    omega
  have hh := int_square_strict_bounds _ _ (by omega) hs
  omega

theorem large_e_range_half (n e D : Int) (hn : 78≤n) (hD : 0≤D)
    (h : (2*e-n)*(2*e-n)+8*D≤6*(n-1)+40) : n≤3*e ∧ 3*e≤2*n := by
  have ht := slack_half_e_range n hn
  have hs : (3*(2*e-n))*(3*(2*e-n)) < n*n := by
    have hx : (3*(2*e-n))*(3*(2*e-n))=9*((2*e-n)*(2*e-n)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rfl
    rw [hx]
    omega
  have hh := int_square_strict_bounds _ _ (by omega) hs
  omega

theorem large_e_range_one (n e D : Int) (hn : 78≤n) (hD : 0≤D)
    (h : (2*e-n)*(2*e-n)+8*D≤2*(n-1)+40) : 2*n≤5*e ∧ 5*e≤3*n := by
  have ht := slack_one_e_range n hn
  have hs : (5*(2*e-n))*(5*(2*e-n)) < n*n := by
    have hx : (5*(2*e-n))*(5*(2*e-n))=25*((2*e-n)*(2*e-n)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rfl
    rw [hx]
    omega
  have hh := int_square_strict_bounds _ _ (by omega) hs
  omega

/-- Concavity at rational endpoints, with all denominators cleared. -/
theorem scaled_concave_min (n i m l r : Int) (hl : l≤m*i) (hr : m*i≤r) :
    min (l*(m*(n-1)-l)) (r*(m*(n-1)-r)) ≤ (m*m)*(i*(n-1-i)) := by
  have hh := concave_min (m*(n-1)+1) l (m*i) r hl hr
  have he : m*(n-1)+1-1=m*(n-1) := by omega
  rw [he,←Int.mul_sub] at hh
  have he' : m*i*(m*(n-1-i))=(m*m)*(i*(n-1-i)) := by ac_rfl
  rw [he'] at hh
  exact hh

/-- The slack-zero high-leaf quadratic lower bound. -/
theorem large_zero_high_prod (n i : Int) (hn : 78≤n) (hl : n≤8*i) (hr : 10*i≤7*n) :
    320*(i*(n-1-i))≥35*(n*n)-40*n := by
  have hh := scaled_concave_min n i 40 (5*n) (28*n) (by omega) (by omega)
  have h1 : 5*n*(40*(n-1)-5*n)=175*(n*n)-200*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  have h2 : 28*n*(40*(n-1)-28*n)=336*(n*n)-1120*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  rw [h1,h2] at hh
  have ht := zero_high_endpoint n hn
  have hmin : min (175*(n*n)-200*n) (336*(n*n)-1120*n)=175*(n*n)-200*n := by
    rw [Int.min_def]; simp only [show 175*(n*n)-200*n≤336*(n*n)-1120*n by omega,if_true]
  rw [hmin] at hh
  omega

theorem large_zero_forced_prod (n e : Int) (hn : 78≤n) (hl : 3*n≤10*e) (hr : 10*e≤7*n) :
    100*(e*(n-1-e))≥21*(n*n)-70*n := by
  have hh := scaled_concave_min n e 10 (3*n) (7*n) hl hr
  have h1 : 3*n*(10*(n-1)-3*n)=21*(n*n)-30*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  have h2 : 7*n*(10*(n-1)-7*n)=21*(n*n)-70*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  rw [h1,h2] at hh
  rw [Int.min_def] at hh
  split at hh <;> omega

theorem large_half_high_prod (n i : Int) (hn : 78≤n) (hl : n≤6*i) (hr : 3*i≤2*n) :
    36*(i*(n-1-i))≥5*(n*n)-6*n := by
  have hh := scaled_concave_min n i 6 n (4*n) hl (by omega)
  have h1 : n*(6*(n-1)-n)=5*(n*n)-6*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  have h2 : 4*n*(6*(n-1)-4*n)=8*(n*n)-24*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  rw [h1,h2] at hh
  have ht := half_high_endpoint n hn
  rw [Int.min_def] at hh
  split at hh <;> omega

theorem large_half_forced_prod (n i : Int) (hn : 78≤n) (hl : n-3≤3*i) (hr : 3*i≤2*n) :
    9*(i*(n-1-i))≥2*(n*n)-6*n := by
  have hh := scaled_concave_min n i 3 (n-3) (2*n) hl hr
  have h1 : (n-3)*(3*(n-1)-(n-3))=2*(n*n)-6*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  have h2 : 2*n*(3*(n-1)-2*n)=2*(n*n)-6*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  rw [h1,h2] at hh
  simp at hh
  omega

theorem large_one_high_prod (n i : Int) (hn : 78≤n) (hl : n≤6*i) (hr : 5*i≤3*n) :
    180*(i*(n-1-i))≥25*(n*n)-30*n := by
  have hh := scaled_concave_min n i 30 (5*n) (18*n) (by omega) (by omega)
  have h1 : 5*n*(30*(n-1)-5*n)=125*(n*n)-150*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  have h2 : 18*n*(30*(n-1)-18*n)=216*(n*n)-540*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  rw [h1,h2] at hh
  have ht := one_high_endpoint n hn
  rw [Int.min_def] at hh
  split at hh <;> omega

theorem large_one_leaf_level (n e D : Int) (hn : 78≤n)
    (h : (2*e-n)*(2*e-n)+8*D≤2*(n-1)+40) : n≤6*(e-D) := by
  have hh := int_sq_nonneg (2*e-n+2)
  have he : (2*e-n+2)*(2*e-n+2)=(2*e-n)*(2*e-n)+4*(2*e-n)+4 := by
    simp [Int.mul_add,Int.add_mul,Int.mul_comm]; omega
  rw [he] at hh
  omega

#print axioms int_sq_nonneg
#print axioms int_square_strict_bounds
#print axioms bound8_large_budget
#print axioms large_e_range_zero
#print axioms large_e_range_half
#print axioms large_e_range_one
#print axioms scaled_concave_min
#print axioms large_zero_high_prod
#print axioms large_zero_forced_prod
#print axioms large_half_high_prod
#print axioms large_half_forced_prod
#print axioms large_one_high_prod
#print axioms large_one_leaf_level
end TotalDomination
