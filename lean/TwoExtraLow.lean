import TwoExtraGeometry
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)
variable {S : List V} (C : TwoExtra P S)
include C

omit C in
theorem reserved_geodesic_pairing (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (hq : FourCycleFree G) (x v q s : V) (hxp : ¬OnPath P x) (hvp : ¬OnPath P v) (hqp : ¬OnPath P q)
    (hxv : x≠v) (hxq : x≠q) (hvq : v≠q) (hsp : OnPath P s)
    (hx : dist G hc a x<P.e) (hvl : dist G hc a v<P.e) (hql : dist G hc a q<P.e)
    (hres : 4≤(P.e-dist G hc a x)+(P.e-dist G hc a v)+(P.e-dist G hc a q))
    (hpair : ∀ y, ¬OnPath P y → dist G hc a y=P.e →
      ∃ t, ¬OnPath P t ∧ dist G hc a t<P.e ∧ t≠x ∧ t≠v ∧ t≠q ∧ G.adj y t ∧ G.adj y s) :
    (extras P vertices).length+5≤2*deficiency P vertices := by
  classical
  let E := extras P vertices
  let D := fun y => P.e-dist G hc a y
  have hEx : ∀ y∈E, D y=0 → ∃ t, t∈E ∧ 0<D t ∧ t≠x ∧ t≠v ∧ t≠q ∧ G.adj y t ∧ G.adj y s := by
    intro y hy hy0
    have hl := P.maximal y
    have hfar : dist G hc a y=P.e := by unfold D at hy0; omega
    obtain ⟨t,htp,htl,a,b,c,hty,hys⟩ := hpair y ((extra_mem_iff P vertices hall _).mp hy) hfar
    exact ⟨t,(extra_mem_iff P vertices hall _).mpr htp,by unfold D; omega,a,b,c,hty,hys⟩
  let F : V→V := fun y => if h : y∈E ∧ D y=0 then Classical.choose (hEx y h.1 h.2) else y
  have hF : ∀ y∈E, D y=0 → F y∈E ∧ 0<D (F y) ∧ F y≠x ∧ F y≠v ∧ F y≠q ∧ G.adj y (F y) ∧ G.adj y s := by
    intro y hy hy0
    have h : y∈E ∧ D y=0 := ⟨hy,hy0⟩
    simp only [F,h,dif_pos]
    exact Classical.choose_spec (hEx y hy hy0)
  have hinj : ∀ y∈E, ∀ w∈E, D y=0 → D w=0 → F y=F w → y=w := by
    intro y hy w hw hy0 hw0 hf
    by_cases h : y=w
    · exact h
    · exfalso
      have hyF := hF y hy hy0
      have hwF := hF w hw hw0
      rw [←hf] at hwF
      obtain ⟨hyMem,_,_,_,_,hyedge,hys⟩ := hyF
      obtain ⟨_,_,_,_,_,hwedge,hws⟩ := hwF
      exact one_neighbor_per_support G hq (F y) y w s
        (fun h => ((extra_mem_iff P vertices hall _).mp hyMem) (h.symm ▸ hsp)) h
        (G.symm hyedge) (G.symm hwedge) hys hws
  exact reserved_three_pair_bound E (extra_list_nodup P vertices hv) D x v q
    ((extra_mem_iff P vertices hall _).mpr hxp) ((extra_mem_iff P vertices hall _).mpr hvp)
    ((extra_mem_iff P vertices hall _).mpr hqp) hxv hxq hvq
    (by unfold D; omega) (by unfold D; omega) (by unfold D; omega) hres F
    (fun y hy hy0 => ⟨(hF y hy hy0).1,(hF y hy hy0).2.1,(hF y hy hy0).2.2.1,(hF y hy hy0).2.2.2.1,(hF y hy hy0).2.2.2.2.1⟩) hinj

omit C in
/-- Same pairing argument when the fixed support is itself one reserved extra. -/
theorem reserved_geodesic_pairing_extra (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (hq : FourCycleFree G) (x v q : V) (hxp : ¬OnPath P x) (hvp : ¬OnPath P v) (hqp : ¬OnPath P q)
    (hxv : x≠v) (hxq : x≠q) (hvq : v≠q)
    (hx : dist G hc a x<P.e) (hvl : dist G hc a v<P.e) (hql : dist G hc a q<P.e)
    (hres : 4≤(P.e-dist G hc a x)+(P.e-dist G hc a v)+(P.e-dist G hc a q))
    (hpair : ∀ y, ¬OnPath P y → dist G hc a y=P.e →
      ∃ t, ¬OnPath P t ∧ dist G hc a t<P.e ∧ t≠x ∧ t≠v ∧ t≠q ∧ G.adj y t ∧ G.adj y v) :
    (extras P vertices).length+5≤2*deficiency P vertices := by
  classical
  let E := extras P vertices
  let D := fun y => P.e-dist G hc a y
  have hEx : ∀ y∈E, D y=0 → ∃ t, t∈E ∧ 0<D t ∧ t≠x ∧ t≠v ∧ t≠q ∧ G.adj y t ∧ G.adj y v := by
    intro y hy hy0
    have hl := P.maximal y
    have hfar : dist G hc a y=P.e := by unfold D at hy0; omega
    obtain ⟨t,htp,htl,a,b,c,hty,hys⟩ := hpair y ((extra_mem_iff P vertices hall _).mp hy) hfar
    exact ⟨t,(extra_mem_iff P vertices hall _).mpr htp,by unfold D; omega,a,b,c,hty,hys⟩
  let F : V→V := fun y => if h : y∈E ∧ D y=0 then Classical.choose (hEx y h.1 h.2) else y
  have hF : ∀ y∈E, D y=0 → F y∈E ∧ 0<D (F y) ∧ F y≠x ∧ F y≠v ∧ F y≠q ∧ G.adj y (F y) ∧ G.adj y v := by
    intro y hy hy0
    have h : y∈E ∧ D y=0 := ⟨hy,hy0⟩
    simp only [F,h,dif_pos]
    exact Classical.choose_spec (hEx y hy hy0)
  have hinj : ∀ y∈E, ∀ w∈E, D y=0 → D w=0 → F y=F w → y=w := by
    intro y hy w hw hy0 hw0 hf
    by_cases h : y=w
    · exact h
    · exfalso
      have hyF := hF y hy hy0
      have hwF := hF w hw hw0
      rw [←hf] at hwF
      exact one_neighbor_per_support G hq (F y) y w v hyF.2.2.2.1 h
        (G.symm hyF.2.2.2.2.2.1) (G.symm hwF.2.2.2.2.2.1) hyF.2.2.2.2.2.2 hwF.2.2.2.2.2.2
  exact reserved_three_pair_bound E (extra_list_nodup P vertices hv) D x v q
    ((extra_mem_iff P vertices hall _).mpr hxp) ((extra_mem_iff P vertices hall _).mpr hvp)
    ((extra_mem_iff P vertices hall _).mpr hqp) hxv hxq hvq
    (by unfold D; omega) (by unfold D; omega) (by unfold D; omega) hres F
    (fun y hy hy0 => ⟨(hF y hy hy0).1,(hF y hy hy0).2.1,(hF y hy hy0).2.2.1,(hF y hy hy0).2.2.2.1,(hF y hy hy0).2.2.2.2.1⟩) hinj

/-- The nonterminal-attachment pattern: the far partner count is forced by the
last selected path vertex. -/
theorem two_extra_noend_bound (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (he : 7≤P.e) (hLeaf : ∀ x, x≠a → ¬IsLeaf G x)
    (had : G.adj C.x C.v) (hi : C.i=P.e-3) (hj : C.j=P.e-1)
    (hshape : ∀ l≤P.e, P.p l∈S ↔ l=P.e-1 ∨ (l≤P.e-5 ∧ (l%4=1 ∨ l%4=2)))
    (z : V) (hzp : ¬OnPath P z) (hez : G.adj (P.p P.e) z) (hzx : G.adj z C.x) :
    (extras P vertices).length+5≤2*deficiency P vertices := by
  have hxe : G.adj C.x (P.p (P.e-3)) := hi ▸ C.xe
  have hveu : G.adj C.v (P.p (P.e-1)) := hj ▸ C.ve
  have hl1 := level_adj_path P (i:=P.e-3) (by omega) hxe
  have hl2 := level_adj_path P (i:=P.e) (by omega) (G.symm hez)
  have hl3 := shortest_levels_compatible G hc a _ _ hzx
  have hl4 := shortest_levels_compatible G hc a _ _ had
  have hl5 := level_adj_path P (i:=P.e-1) (by omega) hveu
  have hxlev : dist G hc a C.x=P.e-2 := by omega
  have hzlev : dist G hc a z=P.e-1 := by omega
  have hvlev : dist G hc a C.v=P.e-2 ∨ dist G hc a C.v=P.e-1 := by omega
  have hxz : C.x≠z := by intro h; rw [h] at hxlev; omega
  have hvz : C.v≠z := by
    intro h
    rw [←h] at hez
    have hh := outside_adj_index P ht hq C.vp (by omega : P.e≤P.e) (by omega : P.e-1≤P.e) (G.symm hez) hveu
    omega
  have hFarSupport : ∀ y, dist G hc a y=P.e → ∀ s∈S, G.adj y s → s=C.v ∨ s=P.p (P.e-1) := by
    intro y hy s hsm hys
    by_cases h : s=C.v
    · exact Or.inl h
    · have hne : s≠C.x := by
        intro h'; rw [h'] at hys
        have hh := shortest_levels_compatible G hc a _ _ hys
        omega
      obtain ⟨l,hl,rfl⟩ := C.others s hsm hne h
      have hh := level_adj_path P hl hys
      have hsh := (hshape l hl).mp hsm
      have hl' : l=P.e-1 := by omega
      exact Or.inr (by rw [hl'])
  apply reserved_geodesic_pairing P vertices hv hall hq C.x C.v z (P.p (P.e-1)) C.xp C.vp hzp C.ne hxz hvz
    ⟨P.e-1,by omega,rfl⟩ (by omega) (by omega) (by omega) (by omega)
  intro y hyp hyfar
  have hyn : y∉S := by
    intro hm
    have hyx : y≠C.x := by intro h; rw [h] at hyfar; omega
    have hyv : y≠C.v := by intro h; rw [h] at hyfar; omega
    exact hyp (C.others y hm hyx hyv)
  obtain ⟨s,hsm,hys⟩ := hs y
  obtain ⟨t,hyt,hts⟩ := leaf_or_second_neighbor y s hys (hLeaf y (outside_nonroot P hyp))
  have htn : t∉S := by
    intro htm
    rcases hFarSupport y hyfar s hsm hys with h|h <;> rcases hFarSupport y hyfar t htm hyt with h'|h'
    · exact hts (h'.trans h.symm)
    · rw [h] at hys
      rw [h'] at hyt
      exact ht y C.v (P.p (P.e-1)) hys hveu (G.symm hyt)
    · rw [h] at hys
      rw [h'] at hyt
      exact ht y C.v (P.p (P.e-1)) hyt hveu (G.symm hys)
    · exact hts (h'.trans h.symm)
  have htp : ¬OnPath P t := by
    rintro ⟨l,hl,rfl⟩
    have hly := level_adj_path P hl hyt
    have hlc : l=P.e-1 ∨ l=P.e := by omega
    rcases hFarSupport y hyfar s hsm hys with h|h
    · rw [h] at hys
      rcases hlc with rfl|rfl
      · exact ht y C.v (P.p (P.e-1)) hys hveu (G.symm hyt)
      · exact hq y C.v (P.p (P.e-1)) (P.p P.e) (outside_ne P hyp (by omega)) (outside_ne P C.vp (by omega))
          hys hveu (path_adj_next P (by omega) (by omega) (by omega)) (G.symm hyt)
    · rw [h] at hys
      have hh := outside_adj_index P ht hq hyp hl (by omega : P.e-1≤P.e) hyt hys
      exact hts (by rw [hh,h])
  have htlev := shortest_levels_compatible G hc a _ _ hyt
  have httop := P.maximal t
  obtain ⟨r,hrm,htr⟩ := hs t
  obtain ⟨hsr,hsra,_,_⟩ := support_edge_restrictions (hc:=hc) (a:=a) S ht hq hyn htn hsm hrm hys htr hyt
  have htnfar : dist G hc a t≠P.e := by
    intro hfar
    rcases hFarSupport y hyfar s hsm hys with h|h <;> rcases hFarSupport t hfar r hrm htr with h'|h'
    · exact hsr (h.trans h'.symm)
    · exact hsra (h.symm ▸ h'.symm ▸ hveu)
    · exact hsra (h.symm ▸ h'.symm ▸ G.symm hveu)
    · exact hsr (h.trans h'.symm)
  have hsy : s=P.p (P.e-1) := by
    rcases hFarSupport y hyfar s hsm hys with h|h
    · subst s
      by_cases hrx : r=C.x
      · exact False.elim (hsra (hrx.symm ▸ G.symm had))
      · by_cases hrv : r=C.v
        · exact False.elim (hsr hrv.symm)
        · obtain ⟨l,hl,rfl⟩ := C.others r hrm hrx hrv
          have hrl := level_adj_path P hl htr
          have hsh := (hshape l hl).mp hrm
          have hl' : l=P.e-1 := by omega
          rw [hl'] at hsra
          exact False.elim (hsra hveu)
    · exact h
  rw [hsy] at hys
  have htz : t≠z := by
    intro h
    rw [h] at hyt
    exact hq y z (P.p P.e) (P.p (P.e-1)) (outside_ne P hyp (by omega)) (outside_ne P hzp (by omega))
      hyt (G.symm hez) (terminal_prev_edge P (by omega)) (G.symm hys)
  exact ⟨t,htp,by omega,fun h => htn (h.symm ▸ C.hx),fun h => htn (h.symm ▸ C.hv),htz,hyt,hys⟩

#print axioms reserved_geodesic_pairing
#print axioms reserved_geodesic_pairing_extra
#print axioms two_extra_noend_bound
end TotalDomination
