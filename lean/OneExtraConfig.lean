import ConfigTools
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

structure OneExtra (S : List V) where
  x : V
  i : Nat
  hx : x∈S
  outside : ¬OnPath P x
  others : ∀ y∈S, y≠x → OnPath P y
  hi : i≤P.e
  attach_selected : P.p i∈S
  attach_edge : G.adj x (P.p i)

theorem one_extra_exists (S : List V) (hs : TotalDominates G S) (x : V) (hx : x∈S)
    (hxp : ¬OnPath P x) (hothers : ∀ y∈S, y≠x → OnPath P y) :
    Nonempty (OneExtra P S) := by
  obtain ⟨y,hy,hxy⟩ := hs x
  have hyne : y≠x := by intro h; subst y; exact G.loopless x hxy
  obtain ⟨i,hi,rfl⟩ := hothers y hy hyne
  exact ⟨⟨x,i,hx,hxp,hothers,hi,hy,hxy⟩⟩

variable {S : List V} (C : OneExtra P S)
include C

theorem one_extra_attachment_iff (ht : TriangleFree G) (hq : FourCycleFree G) (j : Nat) (hj : j≤P.e) :
    G.adj C.x (P.p j) ↔ j=C.i := by
  constructor
  · intro h
    exact outside_adj_index P ht hq C.outside hj C.hi h C.attach_edge
  · intro h
    rw [h]
    exact C.attach_edge

theorem one_extra_unused (ht : TriangleFree G) (hq : FourCycleFree G) : 1≤unused P S := by
  have hr := outside_row_le_one P ht hq C.x C.outside
  have h := unused_ge P S _ C.hx
  omega

theorem one_extra_path_cover (ht : TriangleFree G) (hq : FourCycleFree G)
    (j : Nat) (hj : j≤P.e) (hne : j≠C.i) (y : V) (hy : y∈S) (h : G.adj (P.p j) y) :
    OnPath P y := by
  classical
  by_cases he : y=C.x
  · subst y
    exact False.elim (hne ((one_extra_attachment_iff P C ht hq j hj).mp (G.symm h)))
  · exact C.others y hy he

/-- The endpoint-selected branch of case 1: the near-terminal supports form a clique. -/
theorem one_extra_selected_end_clique (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hend : P.p P.e∈S) :
    ∀ s∈S, ∀ t∈S, P.e-2≤dist G hc a s → P.e-2≤dist G hc a t → s=t ∨ G.adj s t := by
  classical
  have hr := (endpoint_row_le_one P (by omega)).2
  have hxrow := outside_row_le_one P ht hq C.x C.outside
  have hu := unused_ge_two P S C.x (P.p P.e) C.hx hend (outside_ne P C.outside (by omega))
  have hex := exact_of_unused_two P S ht hq hs hsl (by omega)
  have hp1 := terminal_prev_edge P (by omega)
  have hp2 : G.adj (P.p (P.e-1)) (P.p (P.e-2)) := path_adj_next P (by omega) (by omega) (by omega)
  have hp3 : G.adj (P.p (P.e-2)) (P.p (P.e-3)) := path_adj_next P (by omega) (by omega) (by omega)
  have hn2 : P.p (P.e-2)∉S := by
    intro hm
    exact distinct_path P (by omega) (by omega) (by omega : P.e≠P.e-2)
      (exact_coverage_no_two P S (P.e-1) (hex _ (by omega)) _ _ hend hm (G.symm hp1) hp2)
  by_cases hi : C.i=P.e
  · have hxend : G.adj C.x (P.p P.e) := hi ▸ C.attach_edge
    have hn1 : P.p (P.e-1)∉S := by
      intro hm
      exact outside_ne P C.outside (by omega)
        (exact_coverage_no_two P S P.e (hex _ (by omega)) _ _ C.hx hm (G.symm hxend) hp1)
    have hh : ∀ y∈S, P.e-2≤dist G hc a y → y=C.x ∨ y=P.p P.e := by
      intro y hy hlev
      by_cases h : y=C.x
      · exact Or.inl h
      · obtain ⟨j,hj,rfl⟩ := C.others y hy h
        rw [P.level j hj] at hlev
        have hcases : j=P.e ∨ j=P.e-1 ∨ j=P.e-2 := by omega
        rcases hcases with h|h|h
        · exact Or.inr (by rw [h])
        · rw [h] at hy; exact False.elim (hn1 hy)
        · rw [h] at hy; exact False.elim (hn2 hy)
    intro s hs' t ht' hl1 hl2
    rcases hh s hs' hl1 with rfl|rfl <;> rcases hh t ht' hl2 with h|h
    · exact Or.inl h.symm
    · rw [h]; exact Or.inr hxend
    · rw [h]; exact Or.inr (G.symm hxend)
    · exact Or.inl h.symm
  · obtain ⟨y,hy,had⟩ := hs (P.p P.e)
    have hyp := one_extra_path_cover P C ht hq P.e (by omega) (Ne.symm hi) y hy had
    have hy' := terminal_neighbor_on_path P y had hyp
    rw [hy'] at hy
    have hn3 : P.p (P.e-3)∉S := by
      intro hm
      exact distinct_path P (by omega) (by omega) (by omega : P.e-1≠P.e-3)
        (exact_coverage_no_two P S (P.e-2) (hex _ (by omega)) _ _ hy hm (G.symm hp2) hp3)
    have hi1 : C.i≠P.e-1 := by
      intro heq
      have hh : G.adj (P.p (P.e-1)) C.x := G.symm (heq ▸ C.attach_edge)
      exact outside_ne P C.outside (by omega)
        (exact_coverage_no_two P S (P.e-1) (hex _ (by omega)) _ _ C.hx hend hh (G.symm hp1))
    have hi2 : C.i≠P.e-2 := by intro h; exact hn2 (h ▸ C.attach_selected)
    have hi3 : C.i≠P.e-3 := by intro h; exact hn3 (h ▸ C.attach_selected)
    have hl := level_adj_path P C.hi C.attach_edge
    have hxi := C.hi
    have hxlow : dist G hc a C.x<P.e-2 := by omega
    have hh : ∀ y∈S, P.e-2≤dist G hc a y → y=P.p P.e ∨ y=P.p (P.e-1) := by
      intro y hy' hlev
      have hne : y≠C.x := by intro h; rw [h] at hlev; omega
      obtain ⟨j,hj,rfl⟩ := C.others y hy' hne
      rw [P.level j hj] at hlev
      have hcases : j=P.e ∨ j=P.e-1 ∨ j=P.e-2 := by omega
      rcases hcases with h|h|h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
      · rw [h] at hy'; exact False.elim (hn2 hy')
    intro s hs' t ht' hl1 hl2
    rcases hh s hs' hl1 with rfl|rfl <;> rcases hh t ht' hl2 with h|h
    · exact Or.inl h.symm
    · rw [h]; exact Or.inr hp1
    · rw [h]; exact Or.inr (G.symm hp1)
    · exact Or.inl h.symm

theorem one_extra_selected_end_bound (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (hsl : 2*S.length=P.e+3) (he : 7≤P.e) (hLeaf : ∀ x, x≠a → ¬IsLeaf G x)
    (hend : P.p P.e∈S) :
    ((extras P vertices).length : Int)-1≤(deficiency P vertices : Int) := by
  apply deficiency_except_one P vertices hv hall C.x C.outside
  intro y hyp hne
  have hl := P.maximal y
  classical
  by_cases hfar : dist G hc a y=P.e
  · have hyn : y∉S := fun hym => hyp (C.others y hym hne)
    have hf := far_unselected_leaf P S ht hq hs (one_extra_selected_end_clique P C ht hq hs hsl he hend) y hyn hfar
    exact False.elim (hLeaf y (outside_nonroot P hyp) hf)
  · omega

/-- When the terminal vertex is unselected, the only possible attachment is
the penultimate selected pair's first member. -/
theorem one_extra_unselected_end_geometry (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hLeaf : ∀ x, x≠a → ¬IsLeaf G x) (hend : P.p P.e∉S) :
    C.i=P.e-2 ∧ P.p (P.e-1)∈S ∧ ∃ z, ¬OnPath P z ∧ G.adj (P.p P.e) z ∧ G.adj z C.x := by
  classical
  have hi := C.hi
  have hiEnd : C.i≠P.e := by intro h; exact hend (h ▸ C.attach_selected)
  obtain ⟨y,hy,had⟩ := hs (P.p P.e)
  have hyp := one_extra_path_cover P C ht hq P.e (by omega) (Ne.symm hiEnd) y hy had
  have hy' := terminal_neighbor_on_path P y had hyp
  rw [hy'] at hy
  obtain ⟨z,hez,hzne⟩ := leaf_or_second_neighbor (P.p P.e) (P.p (P.e-1))
    (terminal_prev_edge P (by omega)) (hLeaf _ (terminal_nonroot P (by omega)))
  have hzp : ¬OnPath P z := fun h => hzne (terminal_neighbor_on_path P z hez h)
  obtain ⟨s,hsm,hzs⟩ := hs z
  have hsc : s=C.x := by
    by_cases h : s=C.x
    · exact h
    · obtain ⟨j,hj,rfl⟩ := C.others s hsm h
      have hj' := outside_adj_index P ht hq hzp hj (by omega) hzs (G.symm hez)
      subst j
      exact False.elim (hend hsm)
  rw [hsc] at hzs
  have hl1 := level_adj_path P C.hi C.attach_edge
  have hl2 := shortest_levels_compatible G hc a _ _ hzs
  have hl3 := level_adj_path P (i:=P.e) (by omega) (G.symm hez)
  have hcase : C.i=P.e-3 ∨ C.i=P.e-2 ∨ C.i=P.e-1 := by omega
  have hp1 := terminal_prev_edge P (by omega)
  have hp2 : G.adj (P.p (P.e-1)) (P.p (P.e-2)) := path_adj_next P (by omega) (by omega) (by omega)
  have hp3 : G.adj (P.p (P.e-2)) (P.p (P.e-3)) := path_adj_next P (by omega) (by omega) (by omega)
  refine ⟨?_,hy,z,hzp,hez,hzs⟩
  rcases hcase with hcase|hcase|hcase
  · have hsel : P.p (P.e-3)∈S := hcase ▸ C.attach_selected
    have hxw : G.adj C.x (P.p (P.e-3)) := hcase ▸ C.attach_edge
    have hrep := two_adj_selected_col P S (P.e-2) _ _ hsel hy (distinct_path P (by omega) (by omega) (by omega)) hp3 (G.symm hp2)
    have hU := one_extra_unused P C ht hq
    have hex := exact_except_one_repeat P S ht hq hs hsl hU _ (by omega) hrep
    obtain ⟨v,hv,huv⟩ := hs (P.p (P.e-1))
    have hvp := one_extra_path_cover P C ht hq (P.e-1) (by omega) (by omega) v hv huv
    obtain ⟨j,hj,rfl⟩ := hvp
    have hj' := (path_edge_iff P (i:=P.e-1) (by omega) hj).mp huv
    have hchoice : j=P.e ∨ j=P.e-2 := by omega
    rcases hchoice with h|h
    · rw [h] at hv; exact False.elim (hend hv)
    · rw [h] at hv
      have hh := exact_coverage_no_two P S (P.e-3) (hex.2 _ (by omega) (by omega)) _ _ C.hx hv (G.symm hxw) (G.symm hp3)
      exact False.elim (outside_ne P C.outside (by omega) hh)
  · exact hcase
  · have hxU : G.adj C.x (P.p (P.e-1)) := hcase ▸ C.attach_edge
    exact False.elim (hq C.x z (P.p P.e) (P.p (P.e-1)) (outside_ne P C.outside (by omega))
      (outside_ne P hzp (by omega)) (G.symm hzs) (G.symm hez) hp1 (G.symm hxU))

/-- Exact selected path pattern for case 1 with terminal vertex unselected. -/
theorem one_extra_unselected_end_shape (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hend : P.p P.e∉S) (hi : C.i=P.e-2) (hu : P.p (P.e-1)∈S) :
    P.e%4=3 ∧ (∀ j≤P.e, (P.p j∈S ↔ j%4=1 ∨ j%4=2)) := by
  have hw : P.p (P.e-2)∈S := hi ▸ C.attach_selected
  have hxw : G.adj C.x (P.p (P.e-2)) := hi ▸ C.attach_edge
  have hp2 : G.adj (P.p (P.e-1)) (P.p (P.e-2)) := path_adj_next P (by omega) (by omega) (by omega)
  have hp3 : G.adj (P.p (P.e-2)) (P.p (P.e-3)) := path_adj_next P (by omega) (by omega) (by omega)
  have hrep := two_adj_selected_col P S (P.e-2) _ _ C.hx hu (outside_ne P C.outside (by omega)) (G.symm hxw) (G.symm hp2)
  have hU := one_extra_unused P C ht hq
  have hex := exact_except_one_repeat P S ht hq hs hsl hU _ (by omega) hrep
  have hn3 : P.p (P.e-3)∉S := by
    intro hm
    have hh := three_adj_selected_col P S (P.e-2) C.x (P.p (P.e-1)) (P.p (P.e-3)) C.hx hu hm
      (outside_ne P C.outside (by omega)) (outside_ne P C.outside (by omega))
      (distinct_path P (by omega) (by omega) (by omega)) (G.symm hxw) (G.symm hp2) hp3
    omega
  have hn0 : P.p 0∉S := by
    intro hm
    have hrow := outside_row_le_one P ht hq C.x C.outside
    have hrow' := (endpoint_row_le_one P (by omega)).1
    have hh := unused_ge_two P S _ _ C.hx hm (outside_ne P C.outside (by omega))
    have hR := repeat_ge P S (P.e-2) (by omega)
    have h := slack_eq P S ht hq hs
    omega
  have hfirst := first_selected_of_path_cover P S hs (one_extra_path_cover P C ht hq 0 (by omega) (by omega))
  have htil := path_period_four (fun j => P.p j∈S) (P.e-2) hn0 hfirst (by
    intro j hj
    exact exact_prefix_local P S hs j (by omega) (hex.2 _ (by omega) (by omega))
      (one_extra_path_cover P C ht hq (j+1) (by omega) (by omega)))
  have hh1 := (htil (P.e-2) (by omega)).mp hw
  have hh2 : ¬ ((P.e-3)%4=1 ∨ (P.e-3)%4=2) := fun h => hn3 ((htil _ (by omega)).mpr h)
  have hemod : P.e%4=3 := by omega
  refine ⟨hemod,?_⟩
  intro j hj
  by_cases h : j≤P.e-2
  · exact htil j h
  · have hh : j=P.e-1 ∨ j=P.e := by omega
    rcases hh with rfl|rfl
    · have hh : (P.e-1)%4=2 := by omega
      simp [hu,hh]
    · simp [hend,hemod]

#print axioms one_extra_exists
#print axioms one_extra_attachment_iff
#print axioms one_extra_unused
#print axioms one_extra_path_cover
#print axioms one_extra_selected_end_clique
#print axioms one_extra_selected_end_bound
#print axioms one_extra_unselected_end_geometry
#print axioms one_extra_unselected_end_shape
end TotalDomination
