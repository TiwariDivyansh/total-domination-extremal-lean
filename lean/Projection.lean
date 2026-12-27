import Lean
namespace TotalDomination
universe u

/-- A natural-valued absolute difference. -/
def gap (a b : Nat) : Nat := (a-b)+(b-a)

theorem gap_triangle (a b c : Nat) : gap a c ≤ gap a b + gap b c := by
  unfold gap
  omega

theorem gap_comm (a b : Nat) : gap a b = gap b a := by
  unfold gap
  omega

variable {V : Type u}

/-- A distance satisfying symmetry and the triangle inequality. -/
structure Distance (V : Type u) where
  d : V → V → Nat
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- Reverse triangle inequality for root-distance labels. -/
theorem root_gap_bounded (M : Distance V) (a x y : V) :
    gap (M.d a x) (M.d a y) ≤ M.d x y := by
  have h1 := M.triangle a x y
  have h2 := M.triangle a y x
  rw [M.symm y x] at h2
  unfold gap
  omega

/-- The exact distance projection estimate used in the threshold addendum.
The vertices px and py are any path points, and their path-distance property
is explicitly required. Choosing the nearest gives the delta form in the text. -/
theorem projection_bound (M : Distance V) (a x y px py : V)
    (hpath : M.d px py = gap (M.d a px) (M.d a py)) :
    M.d x y ≤ gap (M.d a x) (M.d a y) + 2*M.d x px + 2*M.d y py := by
  have h1 := M.triangle x px y
  have h2 := M.triangle px py y
  rw [M.symm py y] at h2
  have h3 := root_gap_bounded M a px x
  rw [M.symm px x] at h3
  have h4 := root_gap_bounded M a y py
  have h5 := gap_triangle (M.d a px) (M.d a x) (M.d a py)
  have h6 := gap_triangle (M.d a x) (M.d a y) (M.d a py)
  rw [hpath] at h2
  omega

#print axioms gap_triangle
#print axioms gap_comm
#print axioms root_gap_bounded
#print axioms projection_bound
end TotalDomination
