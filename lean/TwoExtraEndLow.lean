import TwoExtraLow
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)
variable {S : List V} (C : TwoExtra P S)
include C

theorem two_extra_end_low_bound (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (he : 7≤P.e) (hLeaf : ∀ x, x≠a → ¬IsLeaf G x)
    (had : G.adj C.x C.v) (hi : C.i=P.e-2) (hj : C.j=P.e)
    (hemod : P.e%4=3)
    (hshape : ∀ l≤P.e, P.p l∈S ↔ l≤P.e-2 ∧ (l%4=1 ∨ l%4=2))
    (hvl : dist G hc a C.v=P.e-1) :
    (extras P vertices).length+5≤2*deficiency P vertices := by
  have hxw : G.adj C.x (P.p (P.e-2)) := hi ▸ C.xe
  have hve : G.adj C.v (P.p P.e) := hj ▸ C.ve
  have hl1 := level_adj_path P (i:=P.e-2) (by omega) hxw
  have hl2 := shortest_levels_compatible G hc a _ _ had
  have hxlev : dist G hc a C.x=P.e-2 ∨ dist G hc a C.x=P.e-1 := by omega
  have hqex : ∃ q, ¬OnPath P q ∧ q≠C.x ∧ q≠C.v ∧ dist G hc a q≤P.e-2 ∧
      4≤(P.e-dist G hc a C.x)+(P.e-dist G hc a C.v)+(P.e-dist G hc a q) := by
    rcases hxlev with h|h
    · obtain ⟨q,hxq,hql⟩ := shortest_predecessor (G:=G) (hc:=hc) (a:=a) C.x (by omega)
      have hqp : ¬OnPath P q := by
        rintro ⟨l,hl,rfl⟩
        have hh := outside_adj_index P ht hq C.xp hl (by omega : P.e-2≤P.e) hxq hxw
        have hl' := P.level l hl
        omega
      refine ⟨q,hqp,?_,?_,by omega,by omega⟩
      · intro hh; rw [hh] at hql; omega
      · intro hh; rw [hh,hvl] at hql; omega
    · obtain ⟨q,hvq,hql⟩ := shortest_predecessor (G:=G) (hc:=hc) (a:=a) C.v (by omega)
      have hqp : ¬OnPath P q := by
        rintro ⟨l,hl,rfl⟩
        have hh := outside_adj_index P ht hq C.vp hl (by omega : P.e≤P.e) hvq hve
        have hl' := P.level l hl
        omega
      refine ⟨q,hqp,?_,?_,by omega,by omega⟩
      · intro hh; rw [hh,h] at hql; omega
      · intro hh; rw [hh] at hql; omega
  obtain ⟨q,hqp,hqx,hqv,hql,hres⟩ := hqex
  have hFarSupport : ∀ y, dist G hc a y=P.e → ∀ s∈S, G.adj y s → s=C.x ∨ s=C.v := by
    intro y hy s hsm hys
    by_cases h : s=C.x
    · exact Or.inl h
    · by_cases h' : s=C.v
      · exact Or.inr h'
      · obtain ⟨l,hl,rfl⟩ := C.others s hsm h h'
        have hh := level_adj_path P hl hys
        have hsh := (hshape l hl).mp hsm
        omega
  apply reserved_geodesic_pairing_extra P vertices hv hall hq C.x C.v q C.xp C.vp hqp C.ne (Ne.symm hqx) (Ne.symm hqv)
    (by omega) (by omega) (by omega) hres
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
      exact ht y C.x C.v hys had (G.symm hyt)
    · rw [h] at hys
      rw [h'] at hyt
      exact ht y C.x C.v hyt had (G.symm hys)
    · exact hts (h'.trans h.symm)
  have htp : ¬OnPath P t := by
    rintro ⟨l,hl,rfl⟩
    have hly := level_adj_path P hl hyt
    have hlc : l=P.e-1 ∨ l=P.e := by omega
    rcases hFarSupport y hyfar s hsm hys with h|h
    · rw [h] at hys
      rcases hlc with rfl|rfl
      · exact hq y C.x (P.p (P.e-2)) (P.p (P.e-1)) (outside_ne P hyp (by omega)) (outside_ne P C.xp (by omega))
          hys hxw (path_adj_next P (by omega) (by omega) (by omega)) (G.symm hyt)
      · exact hq y C.x C.v (P.p P.e) (fun h => hyn (h ▸ C.hv)) (outside_ne P C.xp (by omega))
          hys had hve (G.symm hyt)
    · rw [h] at hys
      rcases hlc with rfl|rfl
      · exact hq y C.v (P.p P.e) (P.p (P.e-1)) (outside_ne P hyp (by omega)) (outside_ne P C.vp (by omega))
          hys hve (terminal_prev_edge P (by omega)) (G.symm hyt)
      · exact ht y C.v (P.p P.e) hys hve (G.symm hyt)
  have htlev := shortest_levels_compatible G hc a _ _ hyt
  have httop := P.maximal t
  obtain ⟨r,hrm,htr⟩ := hs t
  obtain ⟨hsr,hsra,_,_⟩ := support_edge_restrictions (hc:=hc) (a:=a) S ht hq hyn htn hsm hrm hys htr hyt
  have htnfar : dist G hc a t≠P.e := by
    intro hfar
    rcases hFarSupport y hyfar s hsm hys with h|h <;> rcases hFarSupport t hfar r hrm htr with h'|h'
    · exact hsr (h.trans h'.symm)
    · exact hsra (h.symm ▸ h'.symm ▸ had)
    · exact hsra (h.symm ▸ h'.symm ▸ G.symm had)
    · exact hsr (h.trans h'.symm)
  have hsy : s=C.v := by
    rcases hFarSupport y hyfar s hsm hys with h|h
    · subst s
      by_cases hrx : r=C.x
      · exact False.elim (hsr hrx.symm)
      · by_cases hrv : r=C.v
        · exact False.elim (hsra (hrv.symm ▸ had))
        · obtain ⟨l,hl,rfl⟩ := C.others r hrm hrx hrv
          have hrl := level_adj_path P hl htr
          have hsh := (hshape l hl).mp hrm
          have hl' : l=P.e-2 := by omega
          rw [hl'] at hsra
          exact False.elim (hsra hxw)
    · exact h
  rw [hsy] at hys
  have htq : t≠q := by intro h; rw [h] at htlev; omega
  exact ⟨t,htp,by omega,fun h => htn (h.symm ▸ C.hx),fun h => htn (h.symm ▸ C.hv),htq,hyt,hys⟩

#print axioms two_extra_end_low_bound
end TotalDomination
