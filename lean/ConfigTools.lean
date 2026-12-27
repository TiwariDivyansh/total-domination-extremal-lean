import WitnessArithmetic
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

theorem distinct_path {i j : Nat} (hi : i≤P.e) (hj : j≤P.e) (hne : i≠j) : P.p i≠P.p j :=
  fun h => hne (index_injective P hi hj h)

theorem outside_ne {x : V} (hx : ¬OnPath P x) {i : Nat} (hi : i≤P.e) : x≠P.p i :=
  fun he => hx ⟨i,hi,he⟩

theorem outside_adj_index (ht : TriangleFree G) (hq : FourCycleFree G) {x : V}
    (hx : ¬OnPath P x) {i j : Nat} (hi : i≤P.e) (hj : j≤P.e)
    (hxi : G.adj x (P.p i)) (hxj : G.adj x (P.p j)) : i=j :=
  true_geodesic_extra_unique G hc a P.p P.e x ht hq P.level P.edge
    (fun _ h => outside_ne P hx h) i j hi hj hxi hxj

theorem level_adj_path {x : V} {i : Nat} (hi : i≤P.e) (h : G.adj x (P.p i)) :
    dist G hc a x≤i+1 ∧ i≤dist G hc a x+1 := by
  have hh := shortest_levels_compatible G hc a _ _ h
  rw [P.level i hi] at hh
  exact hh

theorem path_adj_next {i j : Nat} (hi : i≤P.e) (hj : j≤P.e) (h : i+1=j ∨ j+1=i) :
    G.adj (P.p i) (P.p j) := (path_edge_iff P hi hj).mpr h

theorem outside_nonroot {x : V} (hx : ¬OnPath P x) : x≠a :=
  fun he => hx ⟨0,by omega,he.trans (path_zero_eq_root P).symm⟩

theorem terminal_nonroot (he : 0<P.e) : P.p P.e≠a := by
  intro h
  have hh := P.level P.e (by omega)
  rw [h,dist_self] at hh
  omega

theorem leaf_or_second_neighbor (x s : V) (had : G.adj x s) (hl : ¬IsLeaf G x) :
    ∃ z, G.adj x z ∧ z≠s := by
  classical
  by_cases h : ∃ z, G.adj x z ∧ z≠s
  · exact h
  · exact False.elim (hl ⟨s,had,fun z hz => Classical.byContradiction fun hn => h ⟨z,hz,hn⟩⟩)

theorem three_mem_sum_le (xs : List V) (f : V→Nat) (x y z : V)
    (hx : x∈xs) (hy : y∈xs) (hz : z∈xs) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    f x+f y+f z≤(xs.map f).sum := by
  induction xs with
  | nil => simp at hx
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with h|hx
    · subst w
      have h := two_mem_sum_le ws f y z ((List.mem_cons.mp hy).resolve_left (Ne.symm hxy))
        ((List.mem_cons.mp hz).resolve_left (Ne.symm hxz)) hyz
      omega
    · rcases List.mem_cons.mp hy with h|hy
      · subst w
        have hh := two_mem_sum_le ws f x z ((List.mem_cons.mp hx).resolve_left hxy)
          ((List.mem_cons.mp hz).resolve_left (Ne.symm hyz)) hxz
        omega
      · rcases List.mem_cons.mp hz with h|hz
        · subst w
          have hh := two_mem_sum_le ws f x y ((List.mem_cons.mp hx).resolve_left hxz)
             ((List.mem_cons.mp hy).resolve_left hyz) hxy
          omega
        · have hh := ih hx hy hz
          omega

theorem three_adj_selected_col (S : List V) (j : Nat) (x y z : V)
    (hx : x∈S) (hy : y∈S) (hz : z∈S) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hax : G.adj (P.p j) x) (hay : G.adj (P.p j) y) (haz : G.adj (P.p j) z) :
    3≤colCount G P.p S j := by
  have h := three_mem_sum_le S (fun v => if edgeBool G v (P.p j) then 1 else 0) x y z hx hy hz hxy hxz hyz
  rw [sum_indicator] at h
  have hx' := (edgeBool_true G x (P.p j)).mpr (G.symm hax)
  have hy' := (edgeBool_true G y (P.p j)).mpr (G.symm hay)
  have hz' := (edgeBool_true G z (P.p j)).mpr (G.symm haz)
  unfold colCount
  simpa [hx',hy',hz'] using h

theorem exact_of_unused_two (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (hU : 2≤unused P S) :
    ∀ j≤P.e, colCount G P.p S j=1 := by
  intro j hj
  have hh := slack_eq P S ht hq hs
  have hr := repeat_ge P S j hj
  have hp := dominating_column_positive G P.p S hs j
  omega

theorem exact_except_one_repeat (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (hU : 1≤unused P S)
    (j : Nat) (hj : j≤P.e) (hrep : 2≤colCount G P.p S j) :
    colCount G P.p S j=2 ∧ ∀ i≤P.e, i≠j → colCount G P.p S i=1 := by
  have h := slack_eq P S ht hq hs
  have hr := repeat_ge P S j hj
  refine ⟨by omega,?_⟩
  intro i hi hne
  have hr2 := two_repeats_ge P S i j hi hj hne
  have hp := dominating_column_positive G P.p S hs i
  omega

theorem first_selected_of_path_cover (S : List V) (hs : TotalDominates G S)
    (h : ∀ y∈S, G.adj (P.p 0) y → OnPath P y) : P.p 1∈S := by
  obtain ⟨y,hy,had⟩ := hs (P.p 0)
  obtain ⟨i,hi,rfl⟩ := h y hy had
  have h' := (path_edge_iff P (i:=0) (by omega) hi).mp had
  have hi1 : i=1 := by omega
  simpa [hi1] using hy

/-- Recurrence only requires that the column in question is covered by path vertices. -/
theorem exact_prefix_local (S : List V) (hs : TotalDominates G S)
    (i : Nat) (hi : i+2≤P.e) (hex : colCount G P.p S (i+1)=1)
    (hall : ∀ x∈S, G.adj (P.p (i+1)) x → OnPath P x) :
    P.p (i+2)∈S ↔ P.p i∉S := by
  constructor
  · intro h1 h2
    exact distinct_path P (by omega) hi (by omega) (exact_coverage_no_two P S (i+1) hex _ _ h2 h1
      (G.symm (P.edge i (by omega))) (P.edge (i+1) (by omega)))
  · intro h
    obtain ⟨x,hx,ha⟩ := hs (P.p (i+1))
    obtain ⟨j,hj,rfl⟩ := hall x hx ha
    have hf := (path_edge_iff P (i:=i+1) (by omega) hj).mp ha
    have hj' : j=i ∨ j=i+2 := by omega
    rcases hj' with rfl | rfl
    · exact False.elim (h hx)
    · exact hx

theorem no_selected_triangle_supports (ht : TriangleFree G) (x s t : V)
    (hxs : G.adj x s) (hxt : G.adj x t) (hst : G.adj s t) : False :=
  ht x s t hxs hst (G.symm hxt)

/-- Near-terminal selected vertices forming a clique force every unselected far vertex to be a leaf. -/
theorem far_unselected_leaf (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S)
    (hclique : ∀ s∈S, ∀ t∈S, P.e-2≤dist G hc a s → P.e-2≤dist G hc a t →
      s=t ∨ G.adj s t)
    (y : V) (hy : y∉S) (hfar : dist G hc a y=P.e) : IsLeaf G y := by
  obtain ⟨s,hsm,hys⟩ := hs y
  have hls := shortest_levels_compatible G hc a _ _ hys
  refine ⟨s,hys,?_⟩
  intro z hyz
  have hlz := shortest_levels_compatible G hc a _ _ hyz
  classical
  by_cases hz : z∈S
  · rcases hclique s hsm z hz (by omega) (by omega) with h|h
    · exact h.symm
    · exact False.elim (ht y s z hys h (G.symm hyz))
  · obtain ⟨t,htm,hzt⟩ := hs z
    have hlt := shortest_levels_compatible G hc a _ _ hzt
    rcases hclique s hsm t htm (by omega) (by omega) with h|h
    · rw [←h] at hzt
      exact False.elim ((common_support_forbids_edge G ht y z s hys hzt) hyz)
    · exact False.elim ((adjacent_supports_forbid_edge G hq y z s t
        (fun h => hy (h ▸ htm)) (fun h => hz (h ▸ hsm)) hys hzt h) hyz)

theorem erase_length_plus_one (xs : List V) [DecidableEq V] (x : V) (hx : x∈xs) :
    (xs.erase x).length+1=xs.length := by
  have h := (List.perm_cons_erase hx).length_eq
  simpa using h.symm

theorem erase_sum (xs : List V) [DecidableEq V] (f : V→Nat) (x : V) (hx : x∈xs) :
    (xs.map f).sum=f x+((xs.erase x).map f).sum := by
  have h := sum_perm_nat ((List.perm_cons_erase hx).map f)
  simpa using h

theorem deficiency_except_one (vertices : List V) (hv : vertices.Nodup) (hvAll : ∀ v : V, v∈vertices)
    (x : V) (hxp : ¬OnPath P x)
    (h : ∀ y, ¬OnPath P y → y≠x → dist G hc a y<P.e) :
    ((extras P vertices).length : Int)-1 ≤ (deficiency P vertices : Int) := by
  classical
  let E := extras P vertices
  let F := E.erase x
  have hx : x∈E := (extra_mem_iff P vertices hvAll x).mpr hxp
  have hn := extra_list_nodup P vertices hv
  have hm : ∀ y∈F, 1≤P.e-dist G hc a y := by
    intro y hy
    have hp := (List.Nodup.mem_erase_iff hn).mp hy
    have hz := h y ((extra_mem_iff P vertices hvAll y).mp hp.2) hp.1
    omega
  have hsum := list_sum_mono_nat F (fun _ => 1) (fun y => P.e-dist G hc a y) hm
  rw [list_sum_const_nat,Nat.one_mul] at hsum
  have hl := erase_length_plus_one E x hx
  have hh := erase_sum E (fun y => P.e-dist G hc a y) x hx
  change deficiency P vertices=(P.e-dist G hc a x)+((F.map (fun y => P.e-dist G hc a y)).sum) at hh
  change F.length+1 = (extras P vertices).length at hl
  omega

#print axioms distinct_path
#print axioms outside_ne
#print axioms outside_adj_index
#print axioms level_adj_path
#print axioms path_adj_next
#print axioms outside_nonroot
#print axioms terminal_nonroot
#print axioms leaf_or_second_neighbor
#print axioms three_mem_sum_le
#print axioms three_adj_selected_col
#print axioms exact_of_unused_two
#print axioms exact_except_one_repeat
#print axioms first_selected_of_path_cover
#print axioms exact_prefix_local
#print axioms no_selected_triangle_supports
#print axioms far_unselected_leaf
#print axioms erase_length_plus_one
#print axioms erase_sum
#print axioms deficiency_except_one
end TotalDomination
