import SupportMatching
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)
variable {S : List V} (C : OneExtra P S)
include C

/-- Support indices for the high selected extra branch: put the extra at a
virtual label e+2, then all allowable pairs differ by three in that labeling. -/
noncomputable def highLabel (y : V) : Nat := by
  classical
  exact if y=C.x then P.e+2 else dist G hc a y

theorem highLabel_path (j : Nat) (hj : j≤P.e) : highLabel P C (P.p j)=j := by
  classical
  simp [highLabel,Ne.symm (outside_ne P C.outside hj),P.level j hj]

theorem highLabel_extra : highLabel P C C.x=P.e+2 := by
  classical
  simp [highLabel]

theorem highLabel_periodic (hemod : P.e%4=3)
    (hshape : ∀ j≤P.e, P.p j∈S ↔ j%4=1 ∨ j%4=2) :
    ∀ y∈S, highLabel P C y%4=1 ∨ highLabel P C y%4=2 := by
  classical
  intro y hy
  by_cases h : y=C.x
  · subst y
    rw [highLabel_extra]
    omega
  · obtain ⟨j,hj,rfl⟩ := C.others y hy h
    rw [highLabel_path P C j hj]
    exact (hshape j hj).mp hy

theorem highLabel_injective : ∀ y∈S, ∀ z∈S, highLabel P C y=highLabel P C z → y=z := by
  classical
  intro y hy z hz heq
  by_cases h : y=C.x
  · subst y
    by_cases h' : z=C.x
    · exact h'.symm
    · obtain ⟨j,hj,rfl⟩ := C.others z hz h'
      rw [highLabel_extra,highLabel_path P C j hj] at heq
      omega
  · obtain ⟨i,hi,rfl⟩ := C.others y hy h
    by_cases h' : z=C.x
    · subst z
      rw [highLabel_path P C i hi,highLabel_extra] at heq
      omega
    · obtain ⟨j,hj,rfl⟩ := C.others z hz h'
      rw [highLabel_path P C i hi,highLabel_path P C j hj] at heq
      rw [heq]

theorem high_label_pair (ht : TriangleFree G) (hq : FourCycleFree G)
    (he : 7≤P.e) (hemod : P.e%4=3)
    (hshape : ∀ j≤P.e, P.p j∈S ↔ j%4=1 ∨ j%4=2)
    (hi : C.i=P.e-2) (hlev : dist G hc a C.x=P.e-1)
    {y z s t : V} (hy : y∉S) (hz : z∉S) (hsm : s∈S) (htm : t∈S)
    (hys : G.adj y s) (hzt : G.adj z t) (hyz : G.adj y z) :
    highLabel P C s+3=highLabel P C t ∨ highLabel P C t+3=highLabel P C s := by
  classical
  obtain ⟨hne,hnadj,h1,h2⟩ := support_edge_restrictions S ht hq hy hz hsm htm hys hzt hyz
  have hxw : G.adj C.x (P.p (P.e-2)) := hi ▸ C.attach_edge
  by_cases hsx : s=C.x
  · subst s
    have htx : t≠C.x := Ne.symm hne
    obtain ⟨j,hj,rfl⟩ := C.others t htm htx
    rw [P.level j hj,hlev] at h1 h2
    have hjs := (hshape j hj).mp htm
    have hjw : j≠P.e-2 := by intro h; rw [h] at hnadj; exact hnadj hxw
    have hju : j=P.e-1 := by omega
    rw [highLabel_extra,highLabel_path P C j hj,hju]
    omega
  · obtain ⟨i',hi',rfl⟩ := C.others s hsm hsx
    by_cases htx : t=C.x
    · subst t
      rw [P.level i' hi',hlev] at h1 h2
      have hsi := (hshape i' hi').mp hsm
      have hw : i'≠P.e-2 := by intro h; rw [h] at hnadj; exact hnadj (G.symm hxw)
      have hu : i'=P.e-1 := by omega
      rw [highLabel_extra,highLabel_path P C i' hi',hu]
      omega
    · obtain ⟨j,hj,rfl⟩ := C.others t htm htx
      rw [P.level i' hi',P.level j hj] at h1 h2
      have hsi := (hshape i' hi').mp hsm
      have hsj := (hshape j hj).mp htm
      have hne' : i'≠j := by intro h; exact hne (by rw [h])
      have ha1 : i'+1≠j := fun h => hnadj (path_adj_next P hi' hj (Or.inl h))
      have ha2 : j+1≠i' := fun h => hnadj (path_adj_next P hi' hj (Or.inr h))
      rw [highLabel_path P C i' hi',highLabel_path P C j hj]
      exact periodic_indices_gap_three i' j hsi hsj hne' ha1 ha2 h1 h2

theorem high_label_partner_unique (hemod : P.e%4=3)
    (hshape : ∀ j≤P.e, P.p j∈S ↔ j%4=1 ∨ j%4=2) :
    ∀ s∈S, ∀ t∈S, ∀ u∈S,
      (highLabel P C s+3=highLabel P C t ∨ highLabel P C t+3=highLabel P C s) →
      (highLabel P C s+3=highLabel P C u ∨ highLabel P C u+3=highLabel P C s) → t=u := by
  intro s hs t ht' u hu h1 h2
  apply highLabel_injective P C t ht' u hu
  have hs' := highLabel_periodic P C hemod hshape s hs
  have ht'' := highLabel_periodic P C hemod hshape t ht'
  have hu' := highLabel_periodic P C hemod hshape u hu
  omega

/-- A vertex adjacent to the selected extra cannot have a selected path
support in the high branch. -/
theorem high_extra_no_path_support (ht : TriangleFree G) (hq : FourCycleFree G)
    (he : 7≤P.e) (hemod : P.e%4=3)
    (hshape : ∀ j≤P.e, P.p j∈S ↔ j%4=1 ∨ j%4=2)
    (hi : C.i=P.e-2) (hlev : dist G hc a C.x=P.e-1)
    (y : V) (hyp : ¬OnPath P y) (hyx : G.adj y C.x)
    (j : Nat) (hj : j≤P.e) (hjs : P.p j∈S) (hyj : G.adj y (P.p j)) : False := by
  have hl1 := shortest_levels_compatible G hc a _ _ hyx
  rw [hlev] at hl1
  have hl2 := level_adj_path P hj hyj
  have hjs' := (hshape j hj).mp hjs
  have hjcase : j=P.e-2 ∨ j=P.e-1 := by omega
  have hxw : G.adj C.x (P.p (P.e-2)) := hi ▸ C.attach_edge
  rcases hjcase with rfl|rfl
  · exact ht y C.x (P.p (P.e-2)) hyx hxw (G.symm hyj)
  · exact hq y C.x (P.p (P.e-2)) (P.p (P.e-1))
      (outside_ne P hyp (by omega)) (outside_ne P C.outside (by omega))
      hyx hxw (path_adj_next P (by omega) (by omega) (by omega)) (G.symm hyj)

/-- Any path neighbor of an extra attached to the high selected extra is
the terminal endpoint (unless triangles or four-cycles occur). -/
theorem high_extra_path_neighbor_end (ht : TriangleFree G) (hq : FourCycleFree G)
    (he : 7≤P.e) (hi : C.i=P.e-2) (hlev : dist G hc a C.x=P.e-1)
    (y : V) (hyp : ¬OnPath P y) (hyx : G.adj y C.x)
    (j : Nat) (hj : j≤P.e) (hyj : G.adj y (P.p j)) : j=P.e := by
  have hl1 := shortest_levels_compatible G hc a _ _ hyx
  rw [hlev] at hl1
  have hl2 := level_adj_path P hj hyj
  have hxw : G.adj C.x (P.p (P.e-2)) := hi ▸ C.attach_edge
  have hjcase : j=P.e-3 ∨ j=P.e-2 ∨ j=P.e-1 ∨ j=P.e := by omega
  rcases hjcase with rfl|rfl|rfl|rfl
  · exact False.elim (hq y C.x (P.p (P.e-2)) (P.p (P.e-3))
      (outside_ne P hyp (by omega)) (outside_ne P C.outside (by omega))
      hyx hxw (path_adj_next P (by omega) (by omega) (by omega)) (G.symm hyj))
  · exact False.elim (ht y C.x (P.p (P.e-2)) hyx hxw (G.symm hyj))
  · exact False.elim (hq y C.x (P.p (P.e-2)) (P.p (P.e-1))
      (outside_ne P hyp (by omega)) (outside_ne P C.outside (by omega))
      hyx hxw (path_adj_next P (by omega) (by omega) (by omega)) (G.symm hyj))
  · rfl

theorem one_extra_high_matching (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (he : 7≤P.e) (hemod : P.e%4=3) (hLeaf : ∀ x, x≠a → ¬IsLeaf G x)
    (hend : P.p P.e∉S) (hi : C.i=P.e-2)
    (hshape : ∀ j≤P.e, P.p j∈S ↔ j%4=1 ∨ j%4=2)
    (hlev : dist G hc a C.x=P.e-1) :
    (extras P vertices).length%2=0 ∧ 1≤deficiency P vertices := by
  classical
  let E := extras P vertices
  let R := P.p P.e :: E.erase C.x
  have hxE : C.x∈E := (extra_mem_iff P vertices hall _).mpr C.outside
  have hnE := extra_list_nodup P vertices hv
  have hmem : ∀ y, y∈R ↔ y=P.p P.e ∨ (¬OnPath P y ∧ y≠C.x) := by
    intro y
    change y∈P.p P.e::E.erase C.x ↔ _
    rw [List.mem_cons,List.Nodup.mem_erase_iff hnE,extra_mem_iff P vertices hall]
    constructor
    · intro h
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h.2,h.1⟩
    · intro h
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h.2,h.1⟩
  have hnd : R.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,hnE.erase _⟩
    intro h
    have hh := (List.Nodup.mem_erase_iff hnE).mp h
    exact ((extra_mem_iff P vertices hall _).mp hh.2) ⟨P.e,by omega,rfl⟩
  have hdis : ∀ y∈R, y∉S := by
    intro y hy hys
    rcases (hmem y).mp hy with rfl|⟨hp,hne⟩
    · exact hend hys
    · exact hp (C.others y hys hne)
  have hnonleaf : ∀ y∈R, ¬IsLeaf G y := by
    intro y hy
    rcases (hmem y).mp hy with rfl|⟨hp,_⟩
    · exact hLeaf _ (terminal_nonroot P (by omega))
    · exact hLeaf _ (outside_nonroot P hp)
  have hUnique : ∀ y∈R, ∀ s∈S, ∀ t∈S, G.adj y s → G.adj y t → s=t := by
    intro y hy s hsm t htm hys hyt
    rcases (hmem y).mp hy with rfl|⟨hp,hne⟩
    · have hsp := one_extra_path_cover P C ht hq P.e (by omega) (by omega) s hsm hys
      have htp := one_extra_path_cover P C ht hq P.e (by omega) (by omega) t htm hyt
      exact (terminal_neighbor_on_path P s hys hsp).trans (terminal_neighbor_on_path P t hyt htp).symm
    · by_cases hsx : s=C.x
      · subst s
        by_cases htx : t=C.x
        · exact htx.symm
        · obtain ⟨j,hj,rfl⟩ := C.others t htm htx
          exact False.elim (high_extra_no_path_support P C ht hq he hemod hshape hi hlev y hp hys j hj htm hyt)
      · obtain ⟨i,hi',rfl⟩ := C.others s hsm hsx
        by_cases htx : t=C.x
        · subst t
          exact False.elim (high_extra_no_path_support P C ht hq he hemod hshape hi hlev y hp hyt i hi' hsm hys)
        · obtain ⟨j,hj,rfl⟩ := C.others t htm htx
          rw [outside_adj_index P ht hq hp hi' hj hys hyt]
  have hClose : ∀ y∈R, ∀ z, G.adj y z → z∉S → z∈R := by
    intro y hy z hyz hzn
    apply (hmem z).mpr
    by_cases hzp : OnPath P z
    · obtain ⟨j,hj,rfl⟩ := hzp
      rcases (hmem y).mp hy with rfl|⟨hyp,hne⟩
      · have hu := terminal_neighbor_on_path P _ hyz ⟨j,hj,rfl⟩
        have hsm : P.p (P.e-1)∈S := (hshape _ (by omega)).mpr (Or.inr (by omega))
        exact False.elim (hzn (hu.symm ▸ hsm))
      · obtain ⟨s,hsm,hys⟩ := hs y
        by_cases hsx : s=C.x
        · subst s
          exact Or.inl (by rw [high_extra_path_neighbor_end P C ht hq he hi hlev y hyp hys j hj hyz])
        · obtain ⟨i,hi',rfl⟩ := C.others s hsm hsx
          have hh := outside_adj_index P ht hq hyp hi' hj hys hyz
          exact False.elim (hzn (hh ▸ hsm))
    · exact Or.inr ⟨hzp,fun h => hzn (h ▸ C.hx)⟩
  let Allowed := fun s t : V => highLabel P C s+3=highLabel P C t ∨ highLabel P C t+3=highLabel P C s
  have hAllow : ∀ y∈R, ∀ z∈R, ∀ s∈S, ∀ t∈S, G.adj y s → G.adj z t → G.adj y z → Allowed s t :=
    fun y hy z hz s hsm t htm hys hzt hyz => high_label_pair P C ht hq he hemod hshape hi hlev
      (hdis y hy) (hdis z hz) hsm htm hys hzt hyz
  have heven := support_matching_even R S hnd hq hs hdis hnonleaf hUnique hClose Allowed hAllow
    (high_label_partner_unique P C hemod hshape)
  have hlen : R.length=E.length := by
    have hh := erase_length_plus_one E C.x hxE
    exact hh
  have heven' : E.length%2=0 := by rw [←hlen]; exact heven
  have hD := sum_mem_le E (fun y => P.e-dist G hc a y) C.x hxE
  change P.e-dist G hc a C.x≤deficiency P vertices at hD
  exact ⟨heven',by omega⟩

#print axioms highLabel_path
#print axioms highLabel_extra
#print axioms highLabel_periodic
#print axioms highLabel_injective
#print axioms high_label_pair
#print axioms high_label_partner_unique
#print axioms high_extra_no_path_support
#print axioms high_extra_path_neighbor_end
#print axioms one_extra_high_matching
end TotalDomination
