import OneExtraLow
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

structure TwoExtra (S : List V) where
  x : V
  v : V
  i : Nat
  j : Nat
  hx : x∈S
  hv : v∈S
  ne : x≠v
  xp : ¬OnPath P x
  vp : ¬OnPath P v
  others : ∀ y∈S, y≠x → y≠v → OnPath P y
  hi : i≤P.e
  hj : j≤P.e
  xe : G.adj x (P.p i)
  ve : G.adj v (P.p j)

theorem two_extra_exists (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3)
    (x v : V) (hx : x∈S) (hv : v∈S) (hne : x≠v)
    (hxp : ¬OnPath P x) (hvp : ¬OnPath P v)
    (hothers : ∀ y∈S, y≠x → y≠v → OnPath P y) :
    Nonempty (TwoExtra P S) := by
  obtain ⟨i,hi,hxi⟩ := (small_slack_selected_near P S ht hq hs (by omega) x hx).resolve_left hxp
  obtain ⟨j,hj,hvj⟩ := (small_slack_selected_near P S ht hq hs (by omega) v hv).resolve_left hvp
  exact ⟨⟨x,v,i,j,hx,hv,hne,hxp,hvp,hothers,hi,hj,hxi,hvj⟩⟩

variable {S : List V} (C : TwoExtra P S)
include C

def TwoExtra.swap : TwoExtra P S :=
  ⟨C.v,C.x,C.j,C.i,C.hv,C.hx,Ne.symm C.ne,C.vp,C.xp,
    fun y hy hv hx => C.others y hy hx hv,C.hj,C.hi,C.ve,C.xe⟩

theorem two_extra_exact (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) :
    ∀ j≤P.e, colCount G P.p S j=1 := by
  have h := unused_ge_two P S C.x C.v C.hx C.hv C.ne
  have h1 := outside_row_le_one P ht hq C.x C.xp
  have h2 := outside_row_le_one P ht hq C.v C.vp
  exact exact_of_unused_two P S ht hq hs hsl (by omega)

theorem two_extra_ends (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e) :
    P.p 0∉S ∧ P.p P.e∉S := by
  have hh := slack_eq P S ht hq hs
  have h1 := outside_row_le_one P ht hq C.x C.xp
  have h2 := outside_row_le_one P ht hq C.v C.vp
  have hrow := endpoint_row_le_one P (by omega)
  have h : ∀ j≤P.e, rowCount G P.p P.e (P.p j)≤1 → P.p j∉S := by
    intro j hj hr hm
    have hU := three_mem_sum_le S (fun y => 2-rowCount G P.p P.e y) C.x C.v (P.p j)
      C.hx C.hv hm C.ne (outside_ne P C.xp hj) (outside_ne P C.vp hj)
    change (2-rowCount G P.p P.e C.x)+(2-rowCount G P.p P.e C.v)+(2-rowCount G P.p P.e (P.p j))≤unused P S at hU
    omega
  exact ⟨h 0 (by omega) hrow.1,h P.e (by omega) hrow.2⟩

theorem two_extra_distinct_attachments (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) : C.i≠C.j := by
  intro heq
  have hvj : G.adj C.v (P.p C.i) := heq ▸ C.ve
  exact C.ne (exact_coverage_no_two P S C.i (two_extra_exact P C ht hq hs hsl _ C.hi)
    _ _ C.hx C.hv (G.symm C.xe) (G.symm hvj))

theorem two_extra_path_cover (ht : TriangleFree G) (hq : FourCycleFree G)
    (l : Nat) (hl : l≤P.e) (hi : l≠C.i) (hj : l≠C.j) (y : V) (hy : y∈S)
    (h : G.adj (P.p l) y) : OnPath P y := by
  by_cases hx : y=C.x
  · subst y
    exact False.elim (hi (outside_adj_index P ht hq C.xp hl C.hi (G.symm h) C.xe))
  · by_cases hv : y=C.v
    · subst y
      exact False.elim (hj (outside_adj_index P ht hq C.vp hl C.hj (G.symm h) C.ve))
    · exact C.others y hy hx hv

theorem two_extra_no_terminal_neighbor (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hi : C.i≠P.e) (hj : C.j≠P.e) : P.p (P.e-1)∈S := by
  obtain ⟨y,hy,had⟩ := hs (P.p P.e)
  have hp := two_extra_path_cover P C ht hq P.e (by omega) (Ne.symm hi) (Ne.symm hj) y hy had
  simpa [terminal_neighbor_on_path P y had hp] using hy

theorem two_extra_terminal_witness (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hLeaf : ∀ x, x≠a → ¬IsLeaf G x) :
    ∃ z, ¬OnPath P z ∧ G.adj (P.p P.e) z ∧ (G.adj z C.x ∨ G.adj z C.v) := by
  have hend := (two_extra_ends P C ht hq hs hsl he).2
  obtain ⟨z,hez,hzne⟩ := leaf_or_second_neighbor (P.p P.e) (P.p (P.e-1))
    (terminal_prev_edge P (by omega)) (hLeaf _ (terminal_nonroot P (by omega)))
  have hzp : ¬OnPath P z := fun h => hzne (terminal_neighbor_on_path P z hez h)
  obtain ⟨s,hsm,hzs⟩ := hs z
  refine ⟨z,hzp,hez,?_⟩
  by_cases hx : s=C.x
  · exact Or.inl (hx ▸ hzs)
  · by_cases hv : s=C.v
    · exact Or.inr (hv ▸ hzs)
    · obtain ⟨j,hj,rfl⟩ := C.others s hsm hx hv
      have hh := outside_adj_index P ht hq hzp hj (by omega) hzs (G.symm hez)
      subst j
      exact False.elim (hend hsm)

omit C in
theorem terminal_witness_index (ht : TriangleFree G) (hq : FourCycleFree G)
    (he : 7≤P.e) (x z : V) (hxp : ¬OnPath P x) (hzp : ¬OnPath P z)
    (i : Nat) (hi : i≤P.e) (hine : i≠P.e) (hxi : G.adj x (P.p i))
    (hez : G.adj (P.p P.e) z) (hzx : G.adj z x) :
    i=P.e-3 ∨ i=P.e-2 := by
  have hl1 := level_adj_path P hi hxi
  have hl2 := shortest_levels_compatible G hc a _ _ hzx
  have hl3 := level_adj_path P (i:=P.e) (by omega) (G.symm hez)
  have hne : i≠P.e-1 := by
    intro h
    rw [h] at hxi
    exact hq x z (P.p P.e) (P.p (P.e-1)) (outside_ne P hxp (by omega)) (outside_ne P hzp (by omega))
      (G.symm hzx) (G.symm hez) (terminal_prev_edge P (by omega)) (G.symm hxi)
  omega

theorem two_extra_nonadj_impossible (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hLeaf : ∀ x, x≠a → ¬IsLeaf G x) : G.adj C.x C.v := by
  classical
  by_cases had : G.adj C.x C.v
  · exact had
  · exfalso
    have hp : ∀ x∈S, x≠C.x → x≠C.v → OnPath P x := C.others
    have hxsel : P.p C.i∈S := by
      obtain ⟨s,hsm,hxs⟩ := hs C.x
      have hne : s≠C.x := fun h => G.loopless _ (h ▸ hxs)
      have hne' : s≠C.v := fun h => had (h ▸ hxs)
      obtain ⟨l,hl,rfl⟩ := hp s hsm hne hne'
      have hh := outside_adj_index P ht hq C.xp hl C.hi hxs C.xe
      simpa [hh] using hsm
    have hvsel : P.p C.j∈S := by
      obtain ⟨s,hsm,hvs⟩ := hs C.v
      have hne : s≠C.v := fun h => G.loopless _ (h ▸ hvs)
      have hne' : s≠C.x := fun h => had (G.symm (h ▸ hvs))
      obtain ⟨l,hl,rfl⟩ := hp s hsm hne' hne
      have hh := outside_adj_index P ht hq C.vp hl C.hj hvs C.ve
      simpa [hh] using hsm
    have hend := (two_extra_ends P C ht hq hs hsl he).2
    have hi : C.i≠P.e := fun h => hend (h ▸ hxsel)
    have hj : C.j≠P.e := fun h => hend (h ▸ hvsel)
    have hu := two_extra_no_terminal_neighbor P C ht hq hs hsl he hi hj
    obtain ⟨z,hzp,hez,hzx⟩ := two_extra_terminal_witness P C ht hq hs hsl he hLeaf
    have hex := two_extra_exact P C ht hq hs hsl
    have hlocal : ∀ x∈S, ∀ i≤P.e, ¬OnPath P x → P.p i∈S → i≠P.e → G.adj x (P.p i) → G.adj z x → False := by
      intro x hx i hi' hxp hsel hine hxi hzx'
      rcases terminal_witness_index P ht hq he x z hxp hzp i hi' hine hxi hez hzx' with h|h
      · rw [h] at hsel
        exact distinct_path P (by omega) (by omega) (by omega : P.e-3≠P.e-1)
          (exact_coverage_no_two P S (P.e-2) (hex _ (by omega)) _ _ hsel hu
            (path_adj_next P (by omega) (by omega) (by omega)) (path_adj_next P (by omega) (by omega) (by omega)))
      · rw [h] at hxi
        exact outside_ne P hxp (by omega)
          (exact_coverage_no_two P S (P.e-2) (hex _ (by omega)) _ _ hx hu
            (G.symm hxi) (path_adj_next P (by omega) (by omega) (by omega)))
    rcases hzx with h|h
    · exact hlocal C.x C.hx C.i C.hi C.xp hxsel hi C.xe h
    · exact hlocal C.v C.hv C.j C.hj C.vp hvsel hj C.ve h

#print axioms two_extra_exists
#print axioms two_extra_exact
#print axioms two_extra_ends
#print axioms two_extra_distinct_attachments
#print axioms two_extra_path_cover
#print axioms two_extra_no_terminal_neighbor
#print axioms two_extra_terminal_witness
#print axioms terminal_witness_index
#print axioms two_extra_nonadj_impossible
end TotalDomination
