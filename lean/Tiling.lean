import SlackGeometry
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

/-- Four-period tiling forced by exclusive coverage of interior path vertices.
The lemma also works for prefixes with the same boundary conditions. -/
theorem path_period_four (f : Nat → Prop) (e : Nat)
    (h0 : ¬ f 0) (h1 : f 1)
    (hrec : ∀ i, i+2 ≤ e → (f (i+2) ↔ ¬ f i)) :
    ∀ i ≤ e, f i ↔ i%4=1 ∨ i%4=2 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h : i=0
    · subst i
      simp [h0]
    · by_cases h' : i=1
      · subst i
        simp [h1]
      · have hie : i-2+2=i := by omega
        have hr := hrec (i-2) (by omega)
        rw [hie] at hr
        rw [hr,ih (i-2) (by omega) (by omega)]
        omega

theorem zero_slack_exact_coverage (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1)
    (j : Nat) (hj : j ≤ P.e) : colCount G P.p S j=1 := by
  have h := slack_eq P S ht hq hs
  have hr := repeat_ge P S j hj
  have hp := dominating_column_positive G P.p S hs j
  omega

theorem exact_coverage_no_two (S : List V) (j : Nat)
    (hex : colCount G P.p S j=1) (x y : V) (hx : x∈S) (hy : y∈S)
    (hax : G.adj (P.p j) x) (hay : G.adj (P.p j) y) : x=y := by
  classical
  by_cases h : x=y
  · exact h
  · have h' := two_adj_selected_col P S j x y hx hy h hax hay
    omega

theorem zero_slack_first_selected (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1) (he : 0 < P.e) :
    P.p 1 ∈ S := by
  obtain ⟨x,hx,ha⟩ := hs (P.p 0)
  obtain ⟨i,hi,rfl⟩ := zero_slack_selected_path P S ht hq hs hz x hx
  have hh := (path_edge_iff P (i:=0) (j:=i) (by omega) hi).mp ha
  have h : i=1 := by omega
  simpa [h] using hx

theorem zero_slack_penultimate_selected (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1) (he : 0 < P.e) :
    P.p (P.e-1) ∈ S := by
  obtain ⟨x,hx,ha⟩ := hs (P.p P.e)
  obtain ⟨i,hi,rfl⟩ := zero_slack_selected_path P S ht hq hs hz x hx
  have hh := (path_edge_iff P (i:=P.e) (j:=i) (by omega) hi).mp ha
  have h : i=P.e-1 := by omega
  simpa [h] using hx

theorem zero_slack_recurrence (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1) (i : Nat) (hi : i+2 ≤ P.e) :
    (P.p (i+2) ∈ S ↔ P.p i ∉ S) := by
  have hcol := zero_slack_exact_coverage P S ht hq hs hz (i+1) (by omega)
  have hneq : P.p i ≠ P.p (i+2) := by
    intro h
    have hh := index_injective P (by omega) hi h
    omega
  constructor
  · intro h1 h2
    exact hneq (exact_coverage_no_two P S (i+1) hcol _ _ h2 h1
      (G.symm (P.edge i (by omega))) (P.edge (i+1) (by omega)))
  · intro h
    obtain ⟨x,hx,ha⟩ := hs (P.p (i+1))
    obtain ⟨j,hj,rfl⟩ := zero_slack_selected_path P S ht hq hs hz x hx
    have hf := (path_edge_iff P (i:=i+1) (j:=j) (by omega) hj).mp ha
    have hj' : j=i ∨ j=i+2 := by omega
    rcases hj' with rfl | rfl
    · exact False.elim (h hx)
    · exact hx

/-- The full zero-deficit tiling lemma on an actual graph. -/
theorem zero_slack_tiling (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1) (he : 0 < P.e) :
    P.e%4=3 ∧ ∀ i ≤ P.e, (P.p i ∈ S ↔ i%4=1 ∨ i%4=2) := by
  have hends := zero_slack_endpoints_unselected P S ht hq hs hz he
  have hfirst := zero_slack_first_selected P S ht hq hs hz he
  have hlast := zero_slack_penultimate_selected P S ht hq hs hz he
  have htiling := path_period_four (fun i => P.p i ∈ S) P.e hends.1 hfirst
    (zero_slack_recurrence P S ht hq hs hz)
  have h1 := (htiling (P.e-1) (by omega)).mp hlast
  have h2 : ¬ (P.e%4=1 ∨ P.e%4=2) := fun h => hends.2 ((htiling P.e (by omega)).mpr h)
  exact ⟨by omega,htiling⟩

#print axioms path_period_four
#print axioms zero_slack_exact_coverage
#print axioms exact_coverage_no_two
#print axioms zero_slack_first_selected
#print axioms zero_slack_penultimate_selected
#print axioms zero_slack_recurrence
#print axioms zero_slack_tiling
end TotalDomination
