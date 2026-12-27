import Matching
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

theorem extra_mem_iff (vertices : List V) (hall : ∀ v : V, v∈vertices) (x : V) :
    x∈extras P vertices ↔ ¬ OnPath P x := by
  classical
  unfold extras
  constructor
  · intro h hp
    have hn : x∉pathVertices P := of_decide_eq_true (List.mem_filter.mp h).2
    obtain ⟨i,hi,he⟩ := hp
    apply hn
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),he.symm⟩
  · intro h
    apply List.mem_filter.mpr
    refine ⟨hall x,decide_eq_true ?_⟩
    intro hx
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
    exact h ⟨i,by have hh := List.mem_range.mp hi; omega,he.symm⟩

theorem extra_list_nodup (vertices : List V) (hv : vertices.Nodup) :
    (extras P vertices).Nodup := by
  unfold extras
  exact List.Sublist.nodup List.filter_sublist hv

theorem two_repeats_ge (S : List V) (i j : Nat) (hi : i≤P.e) (hj : j≤P.e) (hne : i≠j) :
    (colCount G P.p S i-1)+(colCount G P.p S j-1)≤repeated P S :=
  two_mem_sum_le (List.range (P.e+1)) (fun i => colCount G P.p S i-1) i j
    (List.mem_range.mpr (by omega)) (List.mem_range.mpr (by omega)) hne

theorem allpath_support_exists (S : List V) (hs : TotalDominates G S) (hall : ∀ x∈S, OnPath P x)
    (x : V) : ∃ i≤P.e, P.p i∈S ∧ G.adj x (P.p i) := by
  obtain ⟨y,hy,hxy⟩ := hs x
  obtain ⟨i,hi,rfl⟩ := hall y hy
  exact ⟨i,hi,hy,hxy⟩

/-- A nonleaf extra with a selected path support has an additional extra neighbor. -/
theorem extra_nonleaf_neighbor (ht : TriangleFree G) (hq : FourCycleFree G) (x : V)
    (hx : ¬ OnPath P x) (hl : ¬ IsLeaf G x) (i : Nat) (hi : i≤P.e)
    (hxi : G.adj x (P.p i)) : ∃ y, ¬OnPath P y ∧ G.adj x y := by
  classical
  by_cases h : ∃ y, ¬OnPath P y ∧ G.adj x y
  · exact h
  · exfalso
    apply hl
    refine ⟨P.p i,hxi,?_⟩
    intro y hy
    by_cases hp : OnPath P y
    · obtain ⟨j,hj,rfl⟩ := hp
      have hh := true_geodesic_extra_unique G hc a P.p P.e x ht hq P.level P.edge
        (fun j hj h => hx ⟨j,hj,h⟩) j i hj hi hy hxi
      rw [hh]
    · exact False.elim (h ⟨y,hp,hy⟩)

theorem extra_support_pair (ht : TriangleFree G) (hq : FourCycleFree G)
    (x y : V) (hx : ¬OnPath P x) (hy : ¬OnPath P y)
    (i j : Nat) (hi : i≤P.e) (hj : j≤P.e)
    (hxi : G.adj x (P.p i)) (hyj : G.adj y (P.p j)) (hxy : G.adj x y) :
    i+2=j ∨ i+3=j ∨ j+2=i ∨ j+3=i := by
  have h1 := shortest_levels_compatible G hc a _ _ hxi
  have h2 := shortest_levels_compatible G hc a _ _ hyj
  have h3 := shortest_levels_compatible G hc a _ _ hxy
  rw [P.level i hi] at h1
  rw [P.level j hj] at h2
  have hne : i≠j := by
    intro h
    subst j
    exact (common_support_forbids_edge G ht x y (P.p i) hxi hyj) hxy
  have hne1 : i+1≠j := by
    intro he
    have ha := (path_edge_iff P hi hj).mpr (Or.inl he)
    exact (adjacent_supports_forbid_edge G hq x y (P.p i) (P.p j)
      (fun h => hx ⟨j,hj,h⟩) (fun h => hy ⟨i,hi,h⟩) hxi hyj ha) hxy
  have hne2 : j+1≠i := by
    intro he
    have ha := (path_edge_iff P hi hj).mpr (Or.inr he)
    exact (adjacent_supports_forbid_edge G hq x y (P.p i) (P.p j)
      (fun h => hx ⟨j,hj,h⟩) (fun h => hy ⟨i,hi,h⟩) hxi hyj ha) hxy
  omega

theorem exact_prefix_recurrence (S : List V) (hs : TotalDominates G S)
    (hall : ∀ x∈S, OnPath P x) (i : Nat) (hi : i+2≤P.e)
    (hex : colCount G P.p S (i+1)=1) :
    P.p (i+2)∈S ↔ P.p i∉S := by
  have hneq : P.p i≠P.p (i+2) := by
    intro h
    have hh := index_injective P (by omega) hi h
    omega
  constructor
  · intro h1 h2
    exact hneq (exact_coverage_no_two P S (i+1) hex _ _ h2 h1
      (G.symm (P.edge i (by omega))) (P.edge (i+1) (by omega)))
  · intro h
    obtain ⟨x,hx,ha⟩ := hs (P.p (i+1))
    obtain ⟨j,hj,rfl⟩ := hall x hx
    have hf := (path_edge_iff P (i:=i+1) (j:=j) (by omega) hj).mp ha
    have hj' : j=i ∨ j=i+2 := by omega
    rcases hj' with rfl | rfl
    · exact False.elim (h hx)
    · exact hx

/-- Deficit-two all-path terminal triple forces the period-four prefix. -/
theorem allpath_terminal_triple_shape (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hall : ∀ x∈S, OnPath P x) (hend : P.p P.e∈S) (hprev : P.p (P.e-1)∈S)
    (hpre2 : P.p (P.e-2)∈S) :
    P.e%4=3 ∧ ∀ i≤P.e-1, (P.p i∈S ↔ i%4=1 ∨ i%4=2) := by
  have hr := (endpoint_row_le_one P (by omega))
  have hu := unused_ge P S (P.p P.e) hend
  have h := slack_eq P S ht hq hs
  have hh := P.edge (P.e-2) (by omega)
  have h' : P.e-2+1=P.e-1 := by omega
  rw [h'] at hh
  have hne : P.p P.e≠P.p (P.e-2) := by
    intro heq
    have heq' := index_injective P (by omega) (by omega) heq
    omega
  have hcol := two_adj_selected_col P S (P.e-1) (P.p P.e) (P.p (P.e-2)) hend hpre2 hne
    (G.symm (terminal_prev_edge P (by omega))) (G.symm hh)
  have hrep := repeat_ge P S (P.e-1) (by omega)
  have h0 : P.p 0∉S := by
    intro hm
    have hne0 : P.p 0≠P.p P.e := by
      intro heq
      have heq' := index_injective P (by omega) (by omega) heq
      omega
    have hu2 := unused_ge_two P S (P.p 0) (P.p P.e) hm hend hne0
    omega
  have hex : ∀ j≤P.e, j≠P.e-1 → colCount G P.p S j=1 := by
    intro j hj hnj
    have htwo := two_repeats_ge P S j (P.e-1) hj (by omega) hnj
    have hp := dominating_column_positive G P.p S hs j
    omega
  obtain ⟨i,hi,hsel,hadi⟩ := allpath_support_exists P S hs hall (P.p 0)
  have hi1 := (path_edge_iff P (i:=0) (j:=i) (by omega) hi).mp hadi
  have hi' : i=1 := by omega
  rw [hi'] at hsel
  have htil := path_period_four (fun i => P.p i∈S) (P.e-1) h0 hsel (by
    intro i hi
    exact exact_prefix_recurrence P S hs hall i (by omega) (hex (i+1) (by omega) (by omega)))
  have h1 := (htil (P.e-1) (by omega)).mp hprev
  have h2 := (htil (P.e-2) (by omega)).mp hpre2
  exact ⟨by omega,htil⟩

/-- Pure integer support-pair geometry for a period-four prefix and terminal triple.
If a support has two distinct allowable partners, they are five apart. -/
theorem triple_support_partner_gap (e i j l : Nat)
    (he : e%4=3) (hi : i≤e) (hj : j≤e) (hl : l≤e)
    (si : i=e ∨ i%4=1 ∨ i%4=2) (sj : j=e ∨ j%4=1 ∨ j%4=2) (sl : l=e ∨ l%4=1 ∨ l%4=2)
    (hij : i+2=j ∨ i+3=j ∨ j+2=i ∨ j+3=i)
    (hil : i+2=l ∨ i+3=l ∨ l+2=i ∨ l+3=i) (hne : j≠l) :
    j+5=l ∨ l+5=j := by omega

/-- Four-edge walk between the two supports of two neighbors of an extra. -/
theorem two_extra_neighbors_support_distance (x y z : V) (j l : Nat)
    (hyj : G.adj y (P.p j)) (hzl : G.adj z (P.p l))
    (hxy : G.adj x y) (hxz : G.adj x z) :
    dist G hc (P.p j) (P.p l)≤4 := by
  have hw : WalkLen G (P.p j) (P.p l) 4 :=
    WalkLen.cons (G.symm hyj) (WalkLen.cons (G.symm hxy)
      (WalkLen.cons hxz (WalkLen.cons hzl (WalkLen.nil _))))
  exact (dist_shortest G hc _ _).2 4 hw

/-- Deficit two, all selected vertices on the geodesic: the entire first
case of the manuscript's structural alternatives. -/
theorem classification_all_path (vertices : List V) (hv : vertices.Nodup) (hallv : ∀ v : V, v∈vertices)
    (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (hsl : 2*S.length=P.e+3) (he : 7≤P.e) (hLeaf : ∀ x, x≠a → ¬IsLeaf G x)
    (hall : ∀ x∈S, OnPath P x) :
    DeficiencyAlternatives (P.e : Int) ((extras P vertices).length : Int) (deficiency P vertices : Int) := by
  classical
  have hterminal : ¬IsLeaf G (P.p P.e) := by
    apply hLeaf
    intro heq
    have hh := P.level P.e (by omega)
    rw [heq,dist_self] at hh
    omega
  have hend : P.p P.e∈S := by
    by_cases h : P.p P.e∈S
    · exact h
    · exact False.elim (hterminal (terminal_leaf_if_all_path P S ht hq hs (by omega) hall h))
  obtain ⟨u,hu,heu⟩ := hs (P.p P.e)
  have hup := terminal_neighbor_on_path P u heu (hall u hu)
  rw [hup] at hu
  let idx : V→Nat := fun x => Classical.choose (allpath_support_exists P S hs hall x)
  have hidx : ∀ x, idx x≤P.e ∧ P.p (idx x)∈S ∧ G.adj x (P.p (idx x)) :=
    fun x => Classical.choose_spec (allpath_support_exists P S hs hall x)
  have hnonleaf : ∀ x, ¬OnPath P x → ¬IsLeaf G x := by
    intro x hx
    apply hLeaf
    intro heq
    exact hx ⟨0,by omega,heq.trans (path_zero_eq_root P).symm⟩
  by_cases hpre : P.p (P.e-2)∈S
  · obtain ⟨hemod,hshape⟩ := allpath_terminal_triple_shape P S ht hq hs hsl he hall hend hu hpre
    have hidxshape : ∀ x, idx x=P.e ∨ idx x%4=1 ∨ idx x%4=2 := by
      intro x
      by_cases h : idx x=P.e
      · exact Or.inl h
      · exact Or.inr ((hshape (idx x) (by have hh := (hidx x).1; omega)).mp (hidx x).2.1)
    have huniq : ∀ x y z, ¬OnPath P x → ¬OnPath P y → ¬OnPath P z →
        G.adj x y → G.adj x z → y=z := by
      intro x y z hx hy hz hxy hxz
      by_cases h : y=z
      · exact h
      · have hiy := extra_support_pair P ht hq x y hx hy (idx x) (idx y) (hidx x).1 (hidx y).1
          (hidx x).2.2 (hidx y).2.2 hxy
        have hiz := extra_support_pair P ht hq x z hx hz (idx x) (idx z) (hidx x).1 (hidx z).1
          (hidx x).2.2 (hidx z).2.2 hxz
        by_cases heq : idx y=idx z
        · have hz' := (hidx z).2.2
          rw [←heq] at hz'
          exact False.elim (one_neighbor_per_support G hq x y z (P.p (idx y))
            (fun he => hx ⟨idx y,(hidx y).1,he⟩) h hxy hxz (hidx y).2.2 hz')
        · have hgap := triple_support_partner_gap P.e (idx x) (idx y) (idx z) hemod (hidx x).1 (hidx y).1 (hidx z).1
            (hidxshape x) (hidxshape y) (hidxshape z) hiy hiz heq
          have hd := two_extra_neighbors_support_distance P x y z (idx y) (idx z) (hidx y).2.2 (hidx z).2.2 hxy hxz
          rw [geodesic_pair_gap P (idx y) (idx z) (hidx y).1 (hidx z).1] at hd
          unfold gap at hd
          omega
    let F : V→V := fun x => if hx : ¬OnPath P x then Classical.choose
      (extra_nonleaf_neighbor P ht hq x hx (hnonleaf x hx) (idx x) (hidx x).1 (hidx x).2.2) else x
    have hF : ∀ x, ¬OnPath P x → ¬OnPath P (F x) ∧ G.adj x (F x) := by
      intro x hx
      simp only [F,hx,dif_pos]
      exact Classical.choose_spec (extra_nonleaf_neighbor P ht hq x hx (hnonleaf x hx) (idx x) (hidx x).1 (hidx x).2.2)
    let E := extras P vertices
    have hmem : ∀ x∈E, F x∈E := by
      intro x hx
      exact (extra_mem_iff P vertices hallv _).mpr (hF x ((extra_mem_iff P vertices hallv _).mp hx)).1
    have hinv : ∀ x∈E, F (F x)=x := by
      intro x hx
      have hp := (extra_mem_iff P vertices hallv _).mp hx
      have hF' := hF x hp
      have hFF := hF (F x) hF'.1
      exact huniq (F x) (F (F x)) x hF'.1 hFF.1 hp hFF.2 (G.symm hF'.2)
    have hneq : ∀ x∈E, F x≠x := by
      intro x hx heq
      have hh := (hF x ((extra_mem_iff P vertices hallv _).mp hx)).2
      rw [heq] at hh
      exact G.loopless x hh
    have hpair : ∀ x∈E, 1≤(P.e-dist G hc a x)+(P.e-dist G hc a (F x)) := by
      intro x hx
      have hp := (extra_mem_iff P vertices hallv _).mp hx
      have hF' := hF x hp
      have hdiff := extra_support_pair P ht hq x (F x) hp hF'.1 (idx x) (idx (F x))
        (hidx x).1 (hidx (F x)).1 (hidx x).2.2 (hidx (F x)).2.2 hF'.2
      have h1 := shortest_levels_compatible G hc a _ _ (hidx x).2.2
      have h2 := shortest_levels_compatible G hc a _ _ (hidx (F x)).2.2
      rw [P.level (idx x) (hidx x).1] at h1
      rw [P.level (idx (F x)) (hidx (F x)).1] at h2
      have he1 := P.maximal x
      have he2 := P.maximal (F x)
      have hi1 := (hidx x).1
      have hi2 := (hidx (F x)).1
      omega
    have heven := involution_even E (extra_list_nodup P vertices hv) F hmem hinv hneq
    have hgap := involution_deficit E (extra_list_nodup P vertices hv) F (fun x => P.e-dist G hc a x) hmem hinv hpair
    change E.length≤2*deficiency P vertices at hgap
    change (extras P vertices).length%2=0 at heven
    change (extras P vertices).length≤2*deficiency P vertices at hgap
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · have hFar : ∀ x∈extras P vertices, 1≤P.e-dist G hc a x := by
      intro x hx
      have hp := (extra_mem_iff P vertices hallv _).mp hx
      have hmax := P.maximal x
      by_cases hfar : dist G hc a x=P.e
      · obtain ⟨y,hy,hxy⟩ := extra_nonleaf_neighbor P ht hq x hp (hnonleaf x hp)
          (idx x) (hidx x).1 (hidx x).2.2
        have hdiff := extra_support_pair P ht hq x y hp hy (idx x) (idx y)
          (hidx x).1 (hidx y).1 (hidx x).2.2 (hidx y).2.2 hxy
        have h1 := shortest_levels_compatible G hc a _ _ (hidx x).2.2
        have h2 := shortest_levels_compatible G hc a _ _ (hidx y).2.2
        have h3 := shortest_levels_compatible G hc a _ _ hxy
        rw [P.level (idx x) (hidx x).1,hfar] at h1
        rw [P.level (idx y) (hidx y).1] at h2
        have hi2 := (hidx y).1
        have hi1 := (hidx x).1
        have hneq : idx y≠P.e-2 := by
          intro heq
          have hh := (hidx y).2.1
          rw [heq] at hh
          exact hpre hh
        omega
      · omega
    have hh := list_sum_mono_nat (extras P vertices) (fun _ => 1) (fun x => P.e-dist G hc a x) hFar
    rw [list_sum_const_nat,Nat.one_mul] at hh
    change (extras P vertices).length≤deficiency P vertices at hh
    exact Or.inl (by omega)

#print axioms extra_mem_iff
#print axioms extra_list_nodup
#print axioms two_repeats_ge
#print axioms allpath_support_exists
#print axioms extra_nonleaf_neighbor
#print axioms extra_support_pair
#print axioms exact_prefix_recurrence
#print axioms allpath_terminal_triple_shape
#print axioms triple_support_partner_gap
#print axioms two_extra_neighbors_support_distance
#print axioms classification_all_path
end TotalDomination
