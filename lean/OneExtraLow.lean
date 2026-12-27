import ReservedPairing
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)
variable {S : List V} (C : OneExtra P S)
include C

theorem low_far_support (he : 7≤P.e) (hemod : P.e%4=3)
    (hshape : ∀ j≤P.e, P.p j∈S ↔ j%4=1 ∨ j%4=2)
    (hlev : dist G hc a C.x=P.e-2)
    (y : V) (hy : dist G hc a y=P.e) (s : V) (hs : s∈S) (hys : G.adj y s) :
    s=P.p (P.e-1) := by
  by_cases h : s=C.x
  · subst s
    have hh := shortest_levels_compatible G hc a _ _ hys
    omega
  · obtain ⟨j,hj,rfl⟩ := C.others s hs h
    have hl := level_adj_path P hj hys
    have hp := (hshape j hj).mp hs
    have hj' : j=P.e-1 := by omega
    rw [hj']

theorem one_extra_low_bound (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (he : 7≤P.e) (hemod : P.e%4=3) (hLeaf : ∀ x, x≠a → ¬IsLeaf G x)
    (hi : C.i=P.e-2) (hshape : ∀ j≤P.e, P.p j∈S ↔ j%4=1 ∨ j%4=2)
    (hlev : dist G hc a C.x=P.e-2)
    (z : V) (hzp : ¬OnPath P z) (hez : G.adj (P.p P.e) z) (hzx : G.adj z C.x) :
    (extras P vertices).length+5≤2*deficiency P vertices := by
  classical
  have hlz1 := level_adj_path P (i:=P.e) (by omega) (G.symm hez)
  have hlz2 := shortest_levels_compatible G hc a _ _ hzx
  have hzlev : dist G hc a z=P.e-1 := by omega
  obtain ⟨q,hxq,hqlev'⟩ := shortest_predecessor (G:=G) (hc:=hc) (a:=a) C.x (by omega)
  have hqlev : dist G hc a q=P.e-3 := by omega
  have hqp : ¬OnPath P q := by
    rintro ⟨j,hj,rfl⟩
    have hj' := (one_extra_attachment_iff P C ht hq j hj).mp hxq
    have hlevel := P.level j hj
    omega
  let E := extras P vertices
  let D := fun y => P.e-dist G hc a y
  have hxE : C.x∈E := (extra_mem_iff P vertices hall _).mpr C.outside
  have hzE : z∈E := (extra_mem_iff P vertices hall _).mpr hzp
  have hqE : q∈E := (extra_mem_iff P vertices hall _).mpr hqp
  have hxz' : C.x≠z := by intro h; rw [h] at hlev; omega
  have hxq' : C.x≠q := by intro h; rw [h] at hlev; omega
  have hzq' : z≠q := by intro h; rw [h] at hzlev; omega
  have hFarSupport : ∀ y∈E, D y=0 → G.adj y (P.p (P.e-1)) := by
    intro y hy hy0
    have hm := P.maximal y
    have hy' : dist G hc a y=P.e := by unfold D at hy0; omega
    obtain ⟨s,hsm,hys⟩ := hs y
    rw [low_far_support P C he hemod hshape hlev y hy' s hsm hys] at hys
    exact hys
  have hExists : ∀ y∈E, D y=0 → ∃ t, t∈E ∧ 0<D t ∧ t≠C.x ∧ t≠z ∧ t≠q ∧ G.adj y t := by
    intro y hy hy0
    have hyp := (extra_mem_iff P vertices hall _).mp hy
    have hmy := P.maximal y
    have hy' : dist G hc a y=P.e := by unfold D at hy0; omega
    have hyu := hFarSupport y hy hy0
    obtain ⟨t,htp,hyt⟩ := extra_nonleaf_neighbor P ht hq y hyp (hLeaf _ (outside_nonroot P hyp)) (P.e-1) (by omega) hyu
    have htE := (extra_mem_iff P vertices hall _).mpr htp
    have hmt := P.maximal t
    have hlt := shortest_levels_compatible G hc a _ _ hyt
    have ht0 : 0<D t := by
      apply Nat.pos_of_ne_zero
      intro h
      have hh : D t=0 := h
      exact ht y t (P.p (P.e-1)) hyt (hFarSupport t htE hh) (G.symm hyu)
    have htx : t≠C.x := by intro h; rw [h] at hlt; omega
    have htq : t≠q := by intro h; rw [h] at hlt; omega
    have htz : t≠z := by
      intro h
      rw [h] at hyt
      exact hq y z (P.p P.e) (P.p (P.e-1)) (outside_ne P hyp (by omega)) (outside_ne P hzp (by omega))
        hyt (G.symm hez) (terminal_prev_edge P (by omega)) (G.symm hyu)
    exact ⟨t,htE,ht0,htx,htz,htq,hyt⟩
  let F : V→V := fun y => if h : y∈E ∧ D y=0 then Classical.choose (hExists y h.1 h.2) else y
  have hF : ∀ y∈E, D y=0 → F y∈E ∧ 0<D (F y) ∧ F y≠C.x ∧ F y≠z ∧ F y≠q ∧ G.adj y (F y) := by
    intro y hy hy0
    have h : y∈E ∧ D y=0 := ⟨hy,hy0⟩
    simp only [F,h,dif_pos]
    exact Classical.choose_spec (hExists y hy hy0)
  have hinj : ∀ y∈E, ∀ w∈E, D y=0 → D w=0 → F y=F w → y=w := by
    intro y hy w hw hy0 hw0 hf
    by_cases hne : y=w
    · exact hne
    · exfalso
      have hyF := hF y hy hy0
      have hwF := hF w hw hw0
      rw [←hf] at hwF
      exact one_neighbor_per_support G hq (F y) y w (P.p (P.e-1))
        (outside_ne P ((extra_mem_iff P vertices hall _).mp hyF.1) (by omega)) hne
        (G.symm hyF.2.2.2.2.2) (G.symm hwF.2.2.2.2.2) (hFarSupport y hy hy0) (hFarSupport w hw hw0)
  exact reserved_three_pair_bound E (extra_list_nodup P vertices hv) D C.x z q hxE hzE hqE hxz' hxq' hzq'
    (by unfold D; omega) (by unfold D; omega) (by unfold D; omega) (by unfold D; omega) F
    (fun y hy hy0 => ⟨(hF y hy hy0).1,(hF y hy hy0).2.1,(hF y hy hy0).2.2.1,(hF y hy hy0).2.2.2.1,(hF y hy hy0).2.2.2.2.1⟩) hinj

theorem classification_one_extra (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (hsl : 2*S.length=P.e+3) (he : 7≤P.e) (hLeaf : ∀ x, x≠a → ¬IsLeaf G x) :
    DeficiencyAlternatives (P.e : Int) ((extras P vertices).length : Int) (deficiency P vertices : Int) := by
  classical
  by_cases hend : P.p P.e∈S
  · exact Or.inl (one_extra_selected_end_bound P C vertices hv hall ht hq hs hsl he hLeaf hend)
  · obtain ⟨hi,hu,z,hzp,hez,hzx⟩ := one_extra_unselected_end_geometry P C ht hq hs hsl he hLeaf hend
    obtain ⟨hemod,hshape⟩ := one_extra_unselected_end_shape P C ht hq hs hsl he hend hi hu
    have hl1 := level_adj_path P C.hi C.attach_edge
    have hl2 := shortest_levels_compatible G hc a _ _ hzx
    have hl3 := level_adj_path P (i:=P.e) (by omega) (G.symm hez)
    have hmax := P.maximal C.x
    have hcases : dist G hc a C.x=P.e-2 ∨ dist G hc a C.x=P.e-1 := by
      have hx : G.adj C.x (P.p (P.e-2)) := hi ▸ C.attach_edge
      have hh := level_adj_path P (i:=P.e-2) (by omega) hx
      omega
    rcases hcases with hlev|hlev
    · have hh := one_extra_low_bound P C vertices hv hall ht hq hs he hemod hLeaf hi hshape hlev z hzp hez hzx
      exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
    · obtain ⟨hk,hD⟩ := one_extra_high_matching P C vertices hv hall ht hq hs he hemod hLeaf hend hi hshape hlev
      exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))

#print axioms low_far_support
#print axioms one_extra_low_bound
#print axioms classification_one_extra
end TotalDomination
