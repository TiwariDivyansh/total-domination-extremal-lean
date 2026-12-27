import Arithmetic
namespace TotalDomination

def squareCorrection (n : Int) : Int :=
  if n % 8 = 2 then 16 else if n % 8 = 6 then 0 else 4

theorem integer_square_from_gap (x c : Int) (hc : 0 ≤ c)
    (h : x ≤ -c ∨ c ≤ x) : c*c ≤ x*x := by
  have hp : 0 ≤ (x-c)*(x+c) := by
    rcases h with h | h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have heq : (x-c)*(x+c) = x*x-c*c := by
    simp only [Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm c x]
    omega
  rw [heq] at hp
  omega

/-- The closest allowable eccentricity lies on the progression 3 mod 4.
In integer-scaled coordinates this is the required squared rounding loss. -/
theorem nearest_progression_square (n e : Int)
    (hn : n%2=0) (he : e%4=3) :
    squareCorrection n ≤ (2*e-n)*(2*e-n) := by
  have hr : n%8=0 ∨ n%8=2 ∨ n%8=4 ∨ n%8=6 := by omega
  rcases hr with h | h | h | h
  · simp [squareCorrection,h]
    have hgap : 2*e-n ≤ -2 ∨ 2 ≤ 2*e-n := by omega
    exact integer_square_from_gap (2*e-n) 2 (by omega) hgap
  · simp [squareCorrection,h]
    have hgap : 2*e-n ≤ -4 ∨ 4 ≤ 2*e-n := by omega
    exact integer_square_from_gap (2*e-n) 4 (by omega) hgap
  · simp [squareCorrection,h]
    have hgap : 2*e-n ≤ -2 ∨ 2 ≤ 2*e-n := by omega
    exact integer_square_from_gap (2*e-n) 2 (by omega) hgap
  · simp [squareCorrection,h]
    exact integer_square_from_gap (2*e-n) 0 (by omega) (by omega)

def DeficiencyAlternatives (e k D : Int) : Prop :=
    k-1 ≤ D ∨
    (k%2=0 ∧ k ≤ 2*D) ∨
    (e%4=3 ∧ k%2=0 ∧ 1 ≤ D) ∨
    (e%4=3 ∧ k+5 ≤ 2*D)

/-- Parity elimination from the structural alternatives in Lemma 4.
The alternatives are an explicit hypothesis, not proved by this file. -/
theorem even_classification_elimination (e k D : Int) (hk : 6 < k)
    (hD : D ≤ 3) (h : DeficiencyAlternatives e k D) : e%4=3 ∧ 1 ≤ D := by
  rcases h with h | h | h | h <;> omega

theorem odd_classification_elimination (e k D : Int) (hk : k%2=1)
    (hD : D < k-1) (h : DeficiencyAlternatives e k D) : e%4=3 ∧ k+5 ≤ 2*D := by
  rcases h with h | h | h | h <;> omega

/-- Lower bound on eight times (n-1) times the loss for even orders.
This gives the exact rounding correction once Lemma 4 and the slack-one
reduction have been established. Any nonnegative root-averaging term only
increases the loss. -/
theorem even_sharp_loss_conditional (n e k D : Int)
    (hn : n%2=0) (hk : 6 < k) (hD : D ≤ 3)
    (h : DeficiencyAlternatives e k D) :
    8*(n-1)+8+squareCorrection n ≤
      (2*e-n)*(2*e-n)+8*(n-1)+8*D := by
  obtain ⟨he,hD'⟩ := even_classification_elimination e k D hk hD h
  have hsq := nearest_progression_square n e hn he
  omega

theorem odd_sharp_loss_conditional (n e k D : Int)
    (hn : n%2=1) (hk : k%2=1) (hkn : k=n-e-1) (hD : D < k-1)
    (h : DeficiencyAlternatives e k D) :
    10*(n-1)+17+squareCorrection (n+1) ≤
      (2*e-n)*(2*e-n)+8*(n-1)+8*D := by
  obtain ⟨he,hD'⟩ := odd_classification_elimination e k D hk hD h
  have hsq := nearest_progression_square (n+1) e (by omega) he
  have ha := odd_square_scaled n e
  rw [← hkn] at ha
  have heq : 2*e-(n+1) = 2*e-n-1 := by omega
  rw [heq] at hsq
  omega

#print axioms integer_square_from_gap
#print axioms nearest_progression_square
#print axioms even_classification_elimination
#print axioms odd_classification_elimination
#print axioms even_sharp_loss_conditional
#print axioms odd_sharp_loss_conditional
end TotalDomination
