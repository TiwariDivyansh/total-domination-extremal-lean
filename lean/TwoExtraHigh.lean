import TwoExtraEndLow
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)
variable {S : List V} (C : TwoExtra P S)
include C

theorem two_extra_high_support_unique (ht : TriangleFree G) (hq : FourCycleFree G)
    (he : 7≤P.e) (hemod : P.e%4=3) (had : G.adj C.x C.v) (hi : C.i=P.e-2)
    (hshape : ∀ l≤P.e, P.p l∈S ↔ l≤P.e-2 ∧ (l%4=1 ∨ l%4=2))
    (hxlev : dist G hc a C.x=P.e-1) (hvlev : dist G hc a C.v=P.e)
    (y : V) (hyp : ¬OnPath P y) (hyn : y∉S) :
    ∀ s∈S, ∀ t∈S, G.adj y s → G.adj y t → s=t := by
  have hxw : G.adj C.x (P.p (P.e-2)) := hi ▸ C.xe
  have hlocal : ∀ s∈S, s≠C.x → s≠C.v → ∀ r, (r=C.x ∨ r=C.v) → G.adj y s → G.adj y r → False := by
    intro s hsm hsx hsv r hr hys hyr
    obtain ⟨l,hl,rfl⟩ := C.others s hsm hsx hsv
    have hsh := (hshape l hl).mp hsm
    have hls := level_adj_path P hl hys
    have hlr := shortest_levels_compatible G hc a _ _ hyr
    have hcase : l=P.e-2 := by rcases hr with h|h <;> rw [h] at hlr <;> omega
    rw [hcase] at hys
    rcases hr with rfl|rfl
    · exact ht y C.x (P.p (P.e-2)) hyr hxw (G.symm hys)
    · exact hq y C.v C.x (P.p (P.e-2)) (fun h => hyn (h ▸ C.hx)) (outside_ne P C.vp (by omega))
        hyr (G.symm had) hxw (G.symm hys)
  intro s hsm t htm hys hyt
  by_cases hsx : s=C.x
  · subst s
    by_cases htx : t=C.x
    · exact htx.symm
    · by_cases htv : t=C.v
      · subst t; exact False.elim (ht y C.x C.v hys had (G.symm hyt))
      · exact False.elim (hlocal t htm htx htv C.x (Or.inl rfl) hyt hys)
  · by_cases hsv : s=C.v
    · subst s
      by_cases htx : t=C.x
      · subst t; exact False.elim (ht y C.x C.v hyt had (G.symm hys))
      · by_cases htv : t=C.v
        · exact htv.symm
        · exact False.elim (hlocal t htm htx htv C.v (Or.inr rfl) hyt hys)
    · by_cases htx : t=C.x
      · exact False.elim (hlocal s hsm hsx hsv t (Or.inl htx) hys hyt)
      · by_cases htv : t=C.v
        · exact False.elim (hlocal s hsm hsx hsv t (Or.inr htv) hys hyt)
        · obtain ⟨i,hi',rfl⟩ := C.others s hsm hsx hsv
          obtain ⟨j,hj',rfl⟩ := C.others t htm htx htv
          rw [outside_adj_index P ht hq hyp hi' hj' hys hyt]

theorem two_extra_high_no_path_neighbor (ht : TriangleFree G) (hq : FourCycleFree G)
    (he : 7≤P.e) (hi : C.i=P.e-2) (hj : C.j=P.e) (had : G.adj C.x C.v)
    (hxlev : dist G hc a C.x=P.e-1) (hvlev : dist G hc a C.v=P.e)
    (y : V) (hyp : ¬OnPath P y) (hyn : y∉S)
    (r : V) (hr : r=C.x ∨ r=C.v) (hyr : G.adj y r)
    (l : Nat) (hl : l≤P.e) (hyl : G.adj y (P.p l)) : False := by
  have hxw : G.adj C.x (P.p (P.e-2)) := hi ▸ C.xe
  have hve : G.adj C.v (P.p P.e) := hj ▸ C.ve
  have hls := level_adj_path P hl hyl
  have hlr := shortest_levels_compatible G hc a _ _ hyr
  rcases hr with rfl|rfl
  · have hcase : l=P.e-3 ∨ l=P.e-2 ∨ l=P.e-1 ∨ l=P.e := by omega
    rcases hcase with rfl|rfl|rfl|rfl
    · exact hq y C.x (P.p (P.e-2)) (P.p (P.e-3)) (outside_ne P hyp (by omega)) (outside_ne P C.xp (by omega))
        hyr hxw (path_adj_next P (by omega) (by omega) (by omega)) (G.symm hyl)
    · exact ht y C.x (P.p (P.e-2)) hyr hxw (G.symm hyl)
    · exact hq y C.x (P.p (P.e-2)) (P.p (P.e-1)) (outside_ne P hyp (by omega)) (outside_ne P C.xp (by omega))
        hyr hxw (path_adj_next P (by omega) (by omega) (by omega)) (G.symm hyl)
    · exact hq y C.x C.v (P.p P.e) (fun h => hyn (h ▸ C.hv)) (outside_ne P C.xp (by omega))
        hyr had hve (G.symm hyl)
  · have hcase : l=P.e-2 ∨ l=P.e-1 ∨ l=P.e := by omega
    rcases hcase with rfl|rfl|rfl
    · exact hq y C.v C.x (P.p (P.e-2)) (fun h => hyn (h ▸ C.hx)) (outside_ne P C.vp (by omega))
        hyr (G.symm had) hxw (G.symm hyl)
    · exact hq y C.v (P.p P.e) (P.p (P.e-1)) (outside_ne P hyp (by omega)) (outside_ne P C.vp (by omega))
        hyr hve (terminal_prev_edge P (by omega)) (G.symm hyl)
    · exact ht y C.v (P.p P.e) hyr hve (G.symm hyl)

/-- Possible support edges are classified by actual levels. This absorbs the
exceptional pair (w,v) into the difference-two case at the end. -/
theorem two_extra_high_support_pair (ht : TriangleFree G) (hq : FourCycleFree G)
    (he : 7≤P.e) (hemod : P.e%4=3) (had : G.adj C.x C.v) (hi : C.i=P.e-2)
    (hshape : ∀ l≤P.e, P.p l∈S ↔ l≤P.e-2 ∧ (l%4=1 ∨ l%4=2))
    (hxlev : dist G hc a C.x=P.e-1) (hvlev : dist G hc a C.v=P.e)
    {y z s t : V} (hy : y∉S) (hz : z∉S) (hsm : s∈S) (htm : t∈S)
    (hys : G.adj y s) (hzt : G.adj z t) (hyz : G.adj y z) :
    (dist G hc a s+3=dist G hc a t ∨ dist G hc a t+3=dist G hc a s) ∨
    (s=C.v ∧ t=P.p (P.e-2)) ∨ (t=C.v ∧ s=P.p (P.e-2)) := by
  obtain ⟨hne,hnadj,h1,h2⟩ := support_edge_restrictions (hc:=hc) (a:=a) S ht hq hy hz hsm htm hys hzt hyz
  have hxw : G.adj C.x (P.p (P.e-2)) := hi ▸ C.xe
  have hlocal : ∀ s∈S, s≠C.x → s≠C.v → ¬G.adj C.x s →
      dist G hc a C.x≤dist G hc a s+3 → False := by
    intro s hsm hsx hsv hn hl
    obtain ⟨l,hl',rfl⟩ := C.others s hsm hsx hsv
    rw [P.level l hl'] at hl
    have hsh := (hshape l hl').mp hsm
    have heq : l=P.e-2 := by omega
    rw [heq] at hn
    exact hn hxw
  by_cases hsx : s=C.x
  · subst s
    by_cases htx : t=C.x
    · exact False.elim (hne htx.symm)
    · by_cases htv : t=C.v
      · exact False.elim (hnadj (htv.symm ▸ had))
      · exact False.elim (hlocal t htm htx htv hnadj h1)
  · by_cases hsv : s=C.v
    · subst s
      by_cases htx : t=C.x
      · exact False.elim (hnadj (htx.symm ▸ G.symm had))
      · by_cases htv : t=C.v
        · exact False.elim (hne htv.symm)
        · obtain ⟨l,hl,rfl⟩ := C.others t htm htx htv
          rw [hvlev,P.level l hl] at h1
          have hsh := (hshape l hl).mp htm
          have heq : l=P.e-2 := by omega
          exact Or.inr (Or.inl ⟨rfl,by rw [heq]⟩)
    · obtain ⟨i',hi',rfl⟩ := C.others s hsm hsx hsv
      by_cases htx : t=C.x
      · subst t
        exact False.elim (hlocal _ hsm hsx hsv (fun h => hnadj (G.symm h)) h2)
      · by_cases htv : t=C.v
        · subst t
          rw [hvlev,P.level i' hi'] at h2
          have hsh := (hshape i' hi').mp hsm
          have heq : i'=P.e-2 := by omega
          exact Or.inr (Or.inr ⟨rfl,by rw [heq]⟩)
        · obtain ⟨j',hj',rfl⟩ := C.others t htm htx htv
          rw [P.level i' hi',P.level j' hj'] at h1 h2
          have hsi := ((hshape i' hi').mp hsm).2
          have htj := ((hshape j' hj').mp htm).2
          have hne' : i'≠j' := fun h => hne (by rw [h])
          have ha : i'+1≠j' := fun h => hnadj (path_adj_next P hi' hj' (Or.inl h))
          have hb : j'+1≠i' := fun h => hnadj (path_adj_next P hi' hj' (Or.inr h))
          rw [P.level i' hi',P.level j' hj']
          exact Or.inl (periodic_indices_gap_three i' j' hsi htj hne' ha hb h1 h2)


theorem two_extra_high_matching (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (he : 7≤P.e) (hemod : P.e%4=3) (hLeaf : ∀ x, x≠a → ¬IsLeaf G x)
    (had : G.adj C.x C.v) (hi : C.i=P.e-2) (hj : C.j=P.e)
    (hshape : ∀ l≤P.e, P.p l∈S ↔ l≤P.e-2 ∧ (l%4=1 ∨ l%4=2))
    (hxlev : dist G hc a C.x=P.e-1) (hvlev : dist G hc a C.v=P.e) :
    (extras P vertices).length%2=0 ∧ (extras P vertices).length≤2*deficiency P vertices := by
  classical
  let E := extras P vertices
  let E1 := E.erase C.x
  let R := E1.erase C.v
  let D : V→Nat := fun y => P.e-dist G hc a y
  have hnE := extra_list_nodup P vertices hv
  have hnE1 := hnE.erase C.x
  have hnR := hnE1.erase C.v
  have hxE : C.x∈E := (extra_mem_iff P vertices hall _).mpr C.xp
  have hvE : C.v∈E := (extra_mem_iff P vertices hall _).mpr C.vp
  have hvE1 : C.v∈E1 := (List.Nodup.mem_erase_iff hnE).mpr ⟨Ne.symm C.ne,hvE⟩
  have hmem : ∀ y, y∈R ↔ ¬OnPath P y ∧ y≠C.x ∧ y≠C.v := by
    intro y
    change y∈E1.erase C.v ↔ _
    rw [List.Nodup.mem_erase_iff hnE1]
    change y≠C.v ∧ y∈E.erase C.x ↔ _
    rw [List.Nodup.mem_erase_iff hnE,extra_mem_iff P vertices hall]
    constructor
    · rintro ⟨h1,h2,h3⟩; exact ⟨h3,h2,h1⟩
    · rintro ⟨h1,h2,h3⟩; exact ⟨h3,h2,h1⟩
  have hdis : ∀ y∈R, y∉S := by
    intro y hy hys
    obtain ⟨hp,hx,hv⟩ := (hmem y).mp hy
    exact hp (C.others y hys hx hv)
  have hUnique : ∀ y∈R, ∀ s∈S, ∀ t∈S, G.adj y s → G.adj y t → s=t := by
    intro y hy
    exact two_extra_high_support_unique P C ht hq he hemod had hi hshape hxlev hvlev y ((hmem y).mp hy).1 (hdis y hy)
  have hClose : ∀ y∈R, ∀ z, G.adj y z → z∉S → z∈R := by
    intro y hy z hyz hzn
    have hyp := ((hmem y).mp hy).1
    have hzp : ¬OnPath P z := by
      rintro ⟨l,hl,rfl⟩
      obtain ⟨s,hsm,hys⟩ := hs y
      by_cases hx : s=C.x
      · exact two_extra_high_no_path_neighbor P C ht hq he hi hj had hxlev hvlev y hyp (hdis y hy) s (Or.inl hx) hys l hl hyz
      · by_cases hv : s=C.v
        · exact two_extra_high_no_path_neighbor P C ht hq he hi hj had hxlev hvlev y hyp (hdis y hy) s (Or.inr hv) hys l hl hyz
        · obtain ⟨j,hj',rfl⟩ := C.others s hsm hx hv
          have hh := outside_adj_index P ht hq hyp hl hj' hyz hys
          rw [hh] at hzn
          exact hzn hsm
    exact (hmem z).mpr ⟨hzp,fun h => hzn (h.symm ▸ C.hx),fun h => hzn (h.symm ▸ C.hv)⟩
  have hExists : ∀ y∈R, ∃ z∈R, G.adj y z := by
    intro y hy
    obtain ⟨s,hsm,hys⟩ := hs y
    obtain ⟨z,hyz,hne⟩ := leaf_or_second_neighbor y s hys (hLeaf y (outside_nonroot P ((hmem y).mp hy).1))
    have hzn : z∉S := fun h => hne (hUnique y hy z h s hsm hyz hys)
    exact ⟨z,hClose y hy z hyz hzn,hyz⟩
  have hSelectedLevel : ∀ s∈S, dist G hc a s=P.e ∨ dist G hc a s=P.e-1 ∨
      (dist G hc a s≤P.e-2 ∧ (dist G hc a s%4=1 ∨ dist G hc a s%4=2)) := by
    intro s hm
    by_cases hx : s=C.x
    · exact Or.inr (Or.inl (hx ▸ hxlev))
    · by_cases hv : s=C.v
      · exact Or.inl (hv ▸ hvlev)
      · obtain ⟨l,hl,rfl⟩ := C.others s hm hx hv
        rw [P.level l hl]
        exact Or.inr (Or.inr ((hshape l hl).mp hm))
  have hLevelInj : ∀ s∈S, ∀ t∈S, dist G hc a s=dist G hc a t → s=t := by
    intro s hsm t htm heq
    by_cases hsx : s=C.x
    · subst s
      by_cases htx : t=C.x
      · exact htx.symm
      · by_cases htv : t=C.v
        · subst t; omega
        · obtain ⟨l,hl,rfl⟩ := C.others t htm htx htv
          rw [P.level l hl] at heq
          have hh := (hshape l hl).mp htm
          omega
    · by_cases hsv : s=C.v
      · subst s
        by_cases htx : t=C.x
        · subst t; omega
        · by_cases htv : t=C.v
          · exact htv.symm
          · obtain ⟨l,hl,rfl⟩ := C.others t htm htx htv
            rw [P.level l hl] at heq
            have hh := (hshape l hl).mp htm
            omega
      · obtain ⟨l,hl,rfl⟩ := C.others s hsm hsx hsv
        have hh := (hshape l hl).mp hsm
        rw [P.level l hl] at heq
        by_cases htx : t=C.x
        · subst t; omega
        · by_cases htv : t=C.v
          · subst t; omega
          · obtain ⟨j,hj',rfl⟩ := C.others t htm htx htv
            rw [P.level j hj'] at heq
            rw [heq]
  have hAllowed : ∀ y∈R, ∀ z∈R, ∀ s∈S, ∀ t∈S, G.adj y s → G.adj z t → G.adj y z →
      (dist G hc a s+3=dist G hc a t ∨ dist G hc a t+3=dist G hc a s) ∨
      (dist G hc a s=P.e ∧ dist G hc a t=P.e-2) ∨ (dist G hc a t=P.e ∧ dist G hc a s=P.e-2) := by
    intro y hy z hz s hsm t htm hys hzt hyz
    rcases two_extra_high_support_pair P C ht hq he hemod had hi hshape hxlev hvlev
        (hdis y hy) (hdis z hz) hsm htm hys hzt hyz with h|h|h
    · exact Or.inl h
    · rw [h.1,h.2,hvlev,P.level (P.e-2) (by omega)]
      exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · rw [h.1,h.2,hvlev,P.level (P.e-2) (by omega)]
      exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  have hNeighborUnique : ∀ y∈R, ∀ z∈R, ∀ w∈R, G.adj y z → G.adj y w → z=w := by
    intro y hy z hz w hw hyz hyw
    obtain ⟨s,hsm,hys⟩ := hs y
    obtain ⟨t,htm,hzt⟩ := hs z
    obtain ⟨u,hum,hwu⟩ := hs w
    have h1 := hAllowed y hy z hz s hsm t htm hys hzt hyz
    have h2 := hAllowed y hy w hw s hsm u hum hys hwu hyw
    have h3 := hSelectedLevel t htm
    have h4 := hSelectedLevel u hum
    have h5 := shortest_levels_compatible G hc a _ _ hzt
    have h6 := shortest_levels_compatible G hc a _ _ hyz
    have h7 := shortest_levels_compatible G hc a _ _ hyw
    have h8 := shortest_levels_compatible G hc a _ _ hwu
    have htu : dist G hc a t=dist G hc a u := by
      have htmax := P.maximal t
      have humax := P.maximal u
      omega
    have heq := hLevelInj t htm u hum htu
    subst u
    by_cases h : z=w
    · exact h
    · exact False.elim (one_neighbor_per_support G hq y z w t (fun h => hdis y hy (h ▸ htm)) h hyz hyw hzt hwu)
  let F : V→V := fun y => if h : y∈R then Classical.choose (hExists y h) else y
  have hF : ∀ y∈R, F y∈R ∧ G.adj y (F y) := by
    intro y hy
    simp only [F,hy,dif_pos]
    exact Classical.choose_spec (hExists y hy)
  have hMF : ∀ y∈R, F y∈R := fun y hy => (hF y hy).1
  have hInv : ∀ y∈R, F (F y)=y := by
    intro y hy
    have hh := hF y hy
    have hh' := hF (F y) hh.1
    exact hNeighborUnique (F y) hh.1 (F (F y)) hh'.1 y hy hh'.2 (G.symm hh.2)
  have hNe : ∀ y∈R, F y≠y := by
    intro y hy h
    have hh := (hF y hy).2
    rw [h] at hh
    exact G.loopless y hh
  have hFarSupports : ∀ y, dist G hc a y=P.e → ∀ s∈S, G.adj y s → s=C.x ∨ s=C.v := by
    intro y hy s hsm hys
    by_cases hx : s=C.x
    · exact Or.inl hx
    · by_cases hv : s=C.v
      · exact Or.inr hv
      · obtain ⟨l,hl,rfl⟩ := C.others s hsm hx hv
        have hh := level_adj_path P hl hys
        have hsh := (hshape l hl).mp hsm
        omega
  have hPairD : ∀ y∈R, 1≤D y+D (F y) := by
    intro y hy
    have hmy := P.maximal y
    have hmf := P.maximal (F y)
    by_cases h : dist G hc a y=P.e ∧ dist G hc a (F y)=P.e
    · exfalso
      obtain ⟨s,hsm,hys⟩ := hs y
      obtain ⟨t,htm,hft⟩ := hs (F y)
      obtain ⟨hst,hnadj,_,_⟩ := support_edge_restrictions (hc:=hc) (a:=a) S ht hq (hdis y hy) (hdis _ (hMF y hy)) hsm htm hys hft (hF y hy).2
      rcases hFarSupports y h.1 s hsm hys with h1|h1 <;> rcases hFarSupports (F y) h.2 t htm hft with h2|h2
      · exact hst (h1.trans h2.symm)
      · exact hnadj (h1.symm ▸ h2.symm ▸ had)
      · exact hnadj (h1.symm ▸ h2.symm ▸ G.symm had)
      · exact hst (h1.trans h2.symm)
    · unfold D
      omega
  have heven := involution_even R hnR F hMF hInv hNe
  have hsum := involution_deficit R hnR F D hMF hInv hPairD
  have hl1 := erase_length_plus_one E C.x hxE
  have hl2 := erase_length_plus_one E1 C.v hvE1
  change E1.length+1=(extras P vertices).length at hl1
  change R.length+1=E1.length at hl2
  have hs1 := erase_sum E D C.x hxE
  have hs2 := erase_sum E1 D C.v hvE1
  change deficiency P vertices= D C.x+(E1.map D).sum at hs1
  change (E1.map D).sum=D C.v+(R.map D).sum at hs2
  have hDx : D C.x=1 := by unfold D; omega
  have hDv : D C.v=0 := by unfold D; omega
  exact ⟨by omega,by omega⟩

#print axioms two_extra_high_support_unique
#print axioms two_extra_high_no_path_neighbor
#print axioms two_extra_high_support_pair
#print axioms two_extra_high_matching
end TotalDomination
