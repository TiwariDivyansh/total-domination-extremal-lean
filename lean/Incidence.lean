import ShortestPaths
import Coverage

namespace TotalDomination
universe u v
variable {A : Type u} {B : Type v}

/-- Counting incidences by rows and by columns is identical. -/
theorem sum_map_add (xs : List A) (f g : A → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem sum_indicator (xs : List A) (f : A → Bool) :
    (xs.map (fun x => if f x then (1 : Nat) else 0)).sum = xs.countP f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    omega

theorem incidence_double_count (xs : List A) (ys : List B) (r : A → B → Bool) :
    (xs.map (fun x => ys.countP (r x))).sum =
    (ys.map (fun y => xs.countP (fun x => r x y))).sum := by
  induction xs with
  | nil =>
    simp
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [← ih]
      rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    rw [sum_map_add,sum_indicator]
    omega

theorem countP_unique_le_one (xs : List A) (f : A → Bool)
    (hn : xs.Nodup) (hu : ∀ x ∈ xs, ∀ y ∈ xs, f x → f y → x = y) :
    xs.countP f ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hx : f x
    · have hz : ∀ y ∈ xs, ¬ f y := by
        intro y hy hfy
        have hxy := hu x (by simp) y (List.mem_cons_of_mem x hy) hx hfy
        rw [← hxy] at hy
        exact hn'.1 hy
      have hz' := List.countP_eq_zero.mpr hz
      simp [List.countP_cons_of_pos hx,hz']
    · rw [List.countP_cons_of_neg hx]
      exact ih hn'.2 (fun a ha b hb => hu a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

theorem countP_union_le (xs : List A) (f g : A → Bool) :
    xs.countP (fun x => f x || g x) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hf : f x <;> cases hg : g x <;>
      simp [List.countP_cons,hf,hg] <;> omega

variable {V : Type u} (G : Graph V)
noncomputable def edgeBool (x y : V) : Bool := by
  classical
  exact decide (G.adj x y)

theorem edgeBool_true (x y : V) : edgeBool G x y = true ↔ G.adj x y := by
  classical
  simp [edgeBool]

noncomputable def rowCount (p : Nat → V) (e : Nat) (x : V) : Nat :=
  (List.range (e+1)).countP (fun i => edgeBool G x (p i))

noncomputable def colCount (p : Nat → V) (S : List V) (j : Nat) : Nat :=
  S.countP (fun x => edgeBool G x (p j))

def TotalDominates (S : List V) : Prop :=
  ∀ v : V, ∃ x ∈ S, G.adj v x

theorem extra_row_le_one (hc : Connected G) (a : V) (p : Nat → V) (e : Nat)
    (ht : TriangleFree G) (hq : FourCycleFree G)
    (hp : ∀ i, i ≤ e → dist G hc a (p i) = i)
    (hedge : ∀ i, i < e → G.adj (p i) (p (i+1)))
    (x : V) (hx : ∀ i, i ≤ e → x ≠ p i) :
    rowCount G p e x ≤ 1 := by
  unfold rowCount
  apply countP_unique_le_one _ _ List.nodup_range
  intro i hi j hj hxi hxj
  exact true_geodesic_extra_unique G hc a p e x ht hq hp hedge hx i j
    (by have hh := List.mem_range.mp hi; omega) (by have hh := List.mem_range.mp hj; omega)
    ((edgeBool_true G x (p i)).mp hxi) ((edgeBool_true G x (p j)).mp hxj)

theorem path_row_le_two (hc : Connected G) (a : V) (p : Nat → V) (e j : Nat)
    (hj : j ≤ e) (hp : ∀ i, i ≤ e → dist G hc a (p i) = i) :
    rowCount G p e (p j) ≤ 2 := by
  unfold rowCount
  let f := fun i : Nat => decide (i+1=j)
  let g := fun i : Nat => decide (i=j+1)
  have hf : (List.range (e+1)).countP f ≤ 1 := by
    apply countP_unique_le_one _ _ List.nodup_range
    intro i _ k _ hi hk
    simp [f] at hi hk
    omega
  have hg : (List.range (e+1)).countP g ≤ 1 := by
    apply countP_unique_le_one _ _ List.nodup_range
    intro i _ k _ hi hk
    simp [g] at hi hk
    omega
  have hmono : (List.range (e+1)).countP (fun i => edgeBool G (p j) (p i)) ≤
      (List.range (e+1)).countP (fun i => f i || g i) := by
    apply List.countP_mono_left
    intro i hi hadj
    have hie : i ≤ e := by have hh := List.mem_range.mp hi; omega
    have h := shortest_levels_compatible G hc a (p j) (p i)
      ((edgeBool_true G (p j) (p i)).mp hadj)
    rw [hp j hj,hp i hie] at h
    have hne : i ≠ j := by
      intro he
      subst i
      exact G.loopless (p j) ((edgeBool_true G (p j) (p j)).mp hadj)
    simp [f,g]
    omega
  have hsum := countP_union_le (List.range (e+1)) f g
  omega

theorem graph_row_le_two (hc : Connected G) (a : V) (p : Nat → V) (e : Nat)
    (ht : TriangleFree G) (hq : FourCycleFree G)
    (hp : ∀ i, i ≤ e → dist G hc a (p i) = i)
    (hedge : ∀ i, i < e → G.adj (p i) (p (i+1))) (x : V) :
    rowCount G p e x ≤ 2 := by
  classical
  by_cases h : ∃ j, j ≤ e ∧ x = p j
  · obtain ⟨j,hj,rfl⟩ := h
    exact path_row_le_two G hc a p e j hj hp
  · have hx : ∀ i, i ≤ e → x ≠ p i := fun i hi he => h ⟨i,hi,he⟩
    have he := extra_row_le_one G hc a p e ht hq hp hedge x hx
    omega

theorem dominating_column_positive (p : Nat → V) (S : List V)
    (hs : TotalDominates G S) (j : Nat) : 1 ≤ colCount G p S j := by
  obtain ⟨x,hx,hadj⟩ := hs (p j)
  have hp : 0 < colCount G p S j := by
    unfold colCount
    exact List.countP_pos_iff.mpr ⟨x,hx,(edgeBool_true G x (p j)).mpr (G.symm hadj)⟩
  omega

theorem graph_incidence_double_count (p : Nat → V) (e : Nat) (S : List V) :
    (S.map (rowCount G p e)).sum =
    ((List.range (e+1)).map (colCount G p S)).sum :=
  incidence_double_count S (List.range (e+1)) (fun x i => edgeBool G x (p i))

/-- Exact covering deficit for a genuine shortest geodesic. No abstract
incidence equality is assumed: the equality follows by counting both ways. -/
theorem true_geodesic_coverage_deficit (hc : Connected G) (a : V)
    (p : Nat → V) (e : Nat) (S : List V)
    (ht : TriangleFree G) (hq : FourCycleFree G)
    (hp : ∀ i, i ≤ e → dist G hc a (p i) = i)
    (hedge : ∀ i, i < e → G.adj (p i) (p (i+1)))
    (hs : TotalDominates G S) :
    2*S.length = (e+1)
      + ((S.map (rowCount G p e)).map (fun x => 2-x)).sum
      + (((List.range (e+1)).map (colCount G p S)).map (fun x => x-1)).sum := by
  have hrow : ∀ x ∈ S.map (rowCount G p e), x ≤ 2 := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact graph_row_le_two G hc a p e ht hq hp hedge v
  have hcol : ∀ y ∈ (List.range (e+1)).map (colCount G p S), 1 ≤ y := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact dominating_column_positive G p S hs j
  have h := coverage_deficit (S.map (rowCount G p e))
    ((List.range (e+1)).map (colCount G p S)) hrow hcol
    (graph_incidence_double_count G p e S)
  simpa using h

theorem true_geodesic_domination_lower_bound (hc : Connected G) (a : V)
    (p : Nat → V) (e : Nat) (S : List V)
    (ht : TriangleFree G) (hq : FourCycleFree G)
    (hp : ∀ i, i ≤ e → dist G hc a (p i) = i)
    (hedge : ∀ i, i < e → G.adj (p i) (p (i+1)))
    (hs : TotalDominates G S) : e+1 ≤ 2*S.length := by
  have h := true_geodesic_coverage_deficit G hc a p e S ht hq hp hedge hs
  omega

#print axioms sum_map_add
#print axioms sum_indicator
#print axioms incidence_double_count
#print axioms countP_unique_le_one
#print axioms countP_union_le
#print axioms edgeBool_true
#print axioms extra_row_le_one
#print axioms path_row_le_two
#print axioms graph_row_le_two
#print axioms dominating_column_positive
#print axioms graph_incidence_double_count
#print axioms true_geodesic_coverage_deficit
#print axioms true_geodesic_domination_lower_bound
end TotalDomination
