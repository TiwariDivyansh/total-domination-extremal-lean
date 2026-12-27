import TwoExtraConfig
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)
variable {S : List V} (C : TwoExtra P S)
include C

theorem two_extra_end_geometry (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (had : G.adj C.x C.v) (hj : C.j=P.e) :
    C.i=P.e-2 ∧ P.p (P.e-2)∈S ∧ P.p (P.e-1)∉S ∧ P.e%4=3 ∧
    (∀ l≤P.e, P.p l∈S ↔ l≤P.e-2 ∧ (l%4=1 ∨ l%4=2)) := by
  have hex := two_extra_exact P C ht hq hs hsl
  have ⟨hn0,hend⟩ := two_extra_ends P C ht hq hs hsl he
  have hne := two_extra_distinct_attachments P C ht hq hs hsl
  have hve : G.adj C.v (P.p P.e) := hj ▸ C.ve
  have hnu : P.p (P.e-1)∉S := by
    intro hm
    exact outside_ne P C.vp (by omega) (exact_coverage_no_two P S P.e (hex _ (by omega)) _ _ C.hv hm
      (G.symm hve) (terminal_prev_edge P (by omega)))
  have hi := terminal_witness_index P ht hq he C.x C.v C.xp C.vp C.i C.hi (by omega) C.xe (G.symm hve) (G.symm had)
  have hw : P.p (P.e-2)∈S := by
    obtain ⟨s,hsm,hus⟩ := hs (P.p (P.e-1))
    obtain ⟨l,hl,rfl⟩ := two_extra_path_cover P C ht hq (P.e-1) (by omega) (by omega) (by omega) s hsm hus
    have hl' := (path_edge_iff P (i:=P.e-1) (by omega) hl).mp hus
    have hcases : l=P.e-2 ∨ l=P.e := by omega
    rcases hcases with h|h
    · simpa [h] using hsm
    · rw [h] at hsm; exact False.elim (hend hsm)
  have hi' : C.i=P.e-2 := by
    rcases hi with h|h
    · have hxe : G.adj C.x (P.p (P.e-3)) := h ▸ C.xe
      exact False.elim (outside_ne P C.xp (by omega) (exact_coverage_no_two P S (P.e-3) (hex _ (by omega)) _ _ C.hx hw
        (G.symm hxe) (path_adj_next P (by omega) (by omega) (by omega))))
    · exact h
  have hn3 : P.p (P.e-3)∉S := by
    intro hm
    have hxe : G.adj C.x (P.p (P.e-2)) := hi' ▸ C.xe
    exact outside_ne P C.xp (by omega) (exact_coverage_no_two P S (P.e-2) (hex _ (by omega)) _ _ C.hx hm
      (G.symm hxe) (path_adj_next P (by omega) (by omega) (by omega)))
  have hfirst := first_selected_of_path_cover P S hs (two_extra_path_cover P C ht hq 0 (by omega) (by omega) (by omega))
  have htil := path_period_four (fun l => P.p l∈S) (P.e-2) hn0 hfirst (by
    intro l hl
    exact exact_prefix_local P S hs l (by omega) (hex _ (by omega))
      (two_extra_path_cover P C ht hq (l+1) (by omega) (by omega) (by omega)))
  have hwmod := (htil _ (by omega)).mp hw
  have hnmod : ¬ ((P.e-3)%4=1 ∨ (P.e-3)%4=2) := fun h => hn3 ((htil _ (by omega)).mpr h)
  have hemod : P.e%4=3 := by omega
  refine ⟨hi',hw,hnu,hemod,?_⟩
  intro l hl
  by_cases h : l≤P.e-2
  · simpa [h] using htil l h
  · have hh : l=P.e-1 ∨ l=P.e := by omega
    rcases hh with rfl|rfl
    · simp [hnu,h]
    · simp [hend,h]

theorem two_extra_noend_geometry (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hi : C.i≠P.e) (hj : C.j≠P.e)
    (z : V) (hzp : ¬OnPath P z) (hez : G.adj (P.p P.e) z) (hzx : G.adj z C.x) :
    C.i=P.e-3 ∧ C.j=P.e-1 ∧ P.e%4=3 ∧
    (∀ l≤P.e, P.p l∈S ↔ l=P.e-1 ∨ (l≤P.e-5 ∧ (l%4=1 ∨ l%4=2))) := by
  have hex := two_extra_exact P C ht hq hs hsl
  have ⟨hn0,hend⟩ := two_extra_ends P C ht hq hs hsl he
  have hu := two_extra_no_terminal_neighbor P C ht hq hs hsl he hi hj
  have hi' : C.i=P.e-3 := by
    rcases terminal_witness_index P ht hq he C.x z C.xp hzp C.i C.hi hi C.xe hez hzx with h|h
    · exact h
    · have hxe : G.adj C.x (P.p (P.e-2)) := h ▸ C.xe
      exact False.elim (outside_ne P C.xp (by omega) (exact_coverage_no_two P S (P.e-2) (hex _ (by omega))
        _ _ C.hx hu (G.symm hxe) (path_adj_next P (by omega) (by omega) (by omega))))
  have hxe : G.adj C.x (P.p (P.e-3)) := hi' ▸ C.xe
  have hn2 : P.p (P.e-2)∉S := by
    intro hm
    exact outside_ne P C.xp (by omega) (exact_coverage_no_two P S (P.e-3) (hex _ (by omega))
      _ _ C.hx hm (G.symm hxe) (path_adj_next P (by omega) (by omega) (by omega)))
  have hj' : C.j=P.e-1 := by
    obtain ⟨s,hsm,hus⟩ := hs (P.p (P.e-1))
    by_cases hh : s=C.x
    · subst s
      have h := outside_adj_index P ht hq C.xp C.hi (by omega : P.e-1≤P.e) C.xe (G.symm hus)
      omega
    · by_cases hh' : s=C.v
      · subst s
        exact outside_adj_index P ht hq C.vp C.hj (by omega) C.ve (G.symm hus)
      · obtain ⟨l,hl,rfl⟩ := C.others s hsm hh hh'
        have hl' := (path_edge_iff P (i:=P.e-1) (by omega) hl).mp hus
        have hcases : l=P.e-2 ∨ l=P.e := by omega
        rcases hcases with h|h
        · rw [h] at hsm; exact False.elim (hn2 hsm)
        · rw [h] at hsm; exact False.elim (hend hsm)
  have hn3 : P.p (P.e-3)∉S := by
    intro hm
    exact distinct_path P (by omega) (by omega) (by omega : P.e-3≠P.e-1)
      (exact_coverage_no_two P S (P.e-2) (hex _ (by omega)) _ _ hm hu
        (path_adj_next P (by omega) (by omega) (by omega)) (path_adj_next P (by omega) (by omega) (by omega)))
  have hn4 : P.p (P.e-4)∉S := by
    intro hm
    exact outside_ne P C.xp (by omega) (exact_coverage_no_two P S (P.e-3) (hex _ (by omega)) _ _ C.hx hm
      (G.symm hxe) (path_adj_next P (by omega) (by omega) (by omega)))
  have hfirst := first_selected_of_path_cover P S hs (two_extra_path_cover P C ht hq 0 (by omega) (by omega) (by omega))
  have htil := path_period_four (fun l => P.p l∈S) (P.e-3) hn0 hfirst (by
    intro l hl
    exact exact_prefix_local P S hs l (by omega) (hex _ (by omega))
      (two_extra_path_cover P C ht hq (l+1) (by omega) (by omega) (by omega)))
  have hnmod3 : ¬ ((P.e-3)%4=1 ∨ (P.e-3)%4=2) := fun h => hn3 ((htil _ (by omega)).mpr h)
  have hnmod4 : ¬ ((P.e-4)%4=1 ∨ (P.e-4)%4=2) := fun h => hn4 ((htil _ (by omega)).mpr h)
  have hemod : P.e%4=3 := by omega
  refine ⟨hi',hj',hemod,?_⟩
  intro l hl
  by_cases h : l≤P.e-5
  · have hh : l≠P.e-1 := by omega
    simpa [h,hh] using htil l (by omega)
  · have hh : l=P.e-4 ∨ l=P.e-3 ∨ l=P.e-2 ∨ l=P.e-1 ∨ l=P.e := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl
    · simp [hn4,h,show P.e-4≠P.e-1 by omega]
    · simp [hn3,h,show P.e-3≠P.e-1 by omega]
    · simp [hn2,h,show P.e-2≠P.e-1 by omega]
    · simp [hu]
    · simp [hend,h,show P.e≠P.e-1 by omega]

#print axioms two_extra_end_geometry
#print axioms two_extra_noend_geometry
end TotalDomination
