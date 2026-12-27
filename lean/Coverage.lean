import Lean
namespace TotalDomination

theorem slots_sum (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 2) :
    (xs.map (fun x => 2-x)).sum + xs.sum = 2*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, x ≤ 2 := by
      intro x hx
      exact h x (List.mem_cons_of_mem a hx)
    have hh := ih ht
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem repeats_sum (ys : List Nat) (h : ∀ y ∈ ys, 1 ≤ y) :
    (ys.map (fun y => y-1)).sum + ys.length = ys.sum := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    have ha := h a (by simp)
    have ht : ∀ y ∈ ys, 1 ≤ y := by
      intro y hy
      exact h y (List.mem_cons_of_mem a hy)
    have hh := ih ht
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Exact coverage deficit from row and column counts, conditional on the
incidence double count xs.sum = ys.sum. Here xs lists selected-vertex coverage
counts and ys lists geodesic-vertex multiplicities. -/
theorem coverage_deficit (xs ys : List Nat)
    (hx : ∀ x ∈ xs, x ≤ 2) (hy : ∀ y ∈ ys, 1 ≤ y)
    (incidences : xs.sum = ys.sum) :
    2*xs.length = ys.length + (xs.map (fun x => 2-x)).sum +
      (ys.map (fun y => y-1)).sum := by
  have a := slots_sum xs hx
  have b := repeats_sum ys hy
  omega

theorem coverage_lower_bound (xs ys : List Nat)
    (hx : ∀ x ∈ xs, x ≤ 2) (hy : ∀ y ∈ ys, 1 ≤ y)
    (incidences : xs.sum = ys.sum) :
    ys.length ≤ 2*xs.length := by
  have h := coverage_deficit xs ys hx hy incidences
  omega

#print axioms slots_sum
#print axioms repeats_sum
#print axioms coverage_deficit
#print axioms coverage_lower_bound
end TotalDomination
