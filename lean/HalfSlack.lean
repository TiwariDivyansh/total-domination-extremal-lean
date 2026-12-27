import Tiling
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

theorem terminal_neighbor_on_path (z : V) (hz : G.adj (P.p P.e) z)
    (hp : OnPath P z) : z=P.p (P.e-1) := by
  obtain ⟨i,hi,rfl⟩ := hp
  have h := (path_edge_iff P (i:=P.e) (j:=i) (by omega) hi).mp hz
  have he : i=P.e-1 := by omega
  rw [he]

theorem terminal_prev_edge (he : 0<P.e) : G.adj (P.p P.e) (P.p (P.e-1)) := by
  have h := P.edge (P.e-1) (by omega)
  have h' : P.e-1+1=P.e := by omega
  rw [h'] at h
  exact G.symm h

theorem terminal_leaf_if_all_path (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (he : 0<P.e)
    (hall : ∀ x∈S, OnPath P x) (hnot : P.p P.e ∉ S) :
    IsLeaf G (P.p P.e) := by
  refine ⟨P.p (P.e-1), terminal_prev_edge P he,?_⟩
  intro z hz
  classical
  by_cases hp : OnPath P z
  · exact terminal_neighbor_on_path P z hz hp
  · obtain ⟨y,hy,ha⟩ := hs z
    obtain ⟨i,hi,rfl⟩ := hall y hy
    have hh := true_geodesic_extra_unique G hc a P.p P.e z ht hq P.level P.edge
      (fun i hi h => hp ⟨i,hi,h⟩) i P.e hi (by omega) ha (G.symm hz)
    subst i
    exact False.elim (hnot hy)

theorem exhausted_exact (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length=P.e+2)
    (hu : 1 ≤ unused P S) (i : Nat) (hi : i≤P.e) :
    colCount G P.p S i=1 := by
  have h := slack_eq P S ht hq hs
  have h1 := repeat_ge P S i hi
  have h2 := dominating_column_positive G P.p S hs i
  omega

theorem half_slack_all_path_terminal (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length=P.e+2) (he : 7≤P.e)
    (hall : ∀ x∈S, OnPath P x) :
    IsLeaf G (P.p P.e) ∨ ∃ z, G.adj (P.p P.e) z ∧ IsLeaf G z := by
  classical
  by_cases hend : P.p P.e ∈ S
  · have hrow := (endpoint_row_le_one P (by omega)).2
    have hu := unused_ge P S _ hend
    have h := slack_eq P S ht hq hs
    have hex := exhausted_exact P S ht hq hs hz (by omega)
    obtain ⟨y,hy,hady⟩ := hs (P.p P.e)
    have hyp : y=P.p (P.e-1) := terminal_neighbor_on_path P y hady (hall y hy)
    rw [hyp] at hy
    have h1 : P.e-1+1=P.e := by omega
    have h2 : P.e-2+1=P.e-1 := by omega
    have h3 : P.e-3+1=P.e-2 := by omega
    have hprev := terminal_prev_edge P (by omega)
    have hprev2 := P.edge (P.e-2) (by omega)
    rw [h2] at hprev2
    have hprev3 := P.edge (P.e-3) (by omega)
    rw [h3] at hprev3
    have hn2 : P.p (P.e-2) ∉ S := by
      intro hm
      have hh := exact_coverage_no_two P S (P.e-1) (hex _ (by omega)) _ _ hend hm
        (G.symm hprev) (G.symm hprev2)
      have hi := index_injective P (by omega) (by omega) hh
      omega
    have hn3 : P.p (P.e-3) ∉ S := by
      intro hm
      have hh := exact_coverage_no_two P S (P.e-2) (hex _ (by omega)) _ _ hy hm
        hprev2 (G.symm hprev3)
      have hi := index_injective P (by omega) (by omega) hh
      omega
    by_cases hzextra : ∃ z, G.adj (P.p P.e) z ∧ ¬ OnPath P z
    · obtain ⟨z,haz,hzp⟩ := hzextra
      right
      refine ⟨z,haz,P.p P.e,G.symm haz,?_⟩
      intro w hzw
      by_cases hwp : OnPath P w
      · obtain ⟨i,hi,rfl⟩ := hwp
        have hh := true_geodesic_extra_unique G hc a P.p P.e z ht hq P.level P.edge
          (fun i hi h => hzp ⟨i,hi,h⟩) i P.e hi (by omega) hzw (G.symm haz)
        rw [hh]
      · obtain ⟨v,hv,hwv⟩ := hs w
        obtain ⟨j,hj,rfl⟩ := hall v hv
        have hl1 := shortest_levels_compatible G hc a _ _ haz
        have hl2 := shortest_levels_compatible G hc a _ _ hzw
        have hl3 := shortest_levels_compatible G hc a _ _ hwv
        rw [P.level P.e (by omega)] at hl1
        rw [P.level j hj] at hl3
        have hj' : P.e-3≤j := by omega
        have hjcases : j=P.e-3 ∨ j=P.e-2 ∨ j=P.e-1 ∨ j=P.e := by omega
        rcases hjcases with hcase | hcase | hcase | hcase
        · rw [hcase] at hv
          exact False.elim (hn3 hv)
        · rw [hcase] at hv
          exact False.elim (hn2 hv)
        · rw [hcase] at hwv
          exact False.elim ((adjacent_supports_forbid_edge G hq z w (P.p P.e) (P.p (P.e-1))
            (fun heq => hzp ⟨P.e-1,by omega,heq⟩)
            (fun heq => hwp ⟨P.e,by omega,heq⟩)
            (G.symm haz) hwv hprev) hzw)
        · rw [hcase] at hwv
          exact False.elim ((common_support_forbids_edge G ht z w (P.p P.e)
            (G.symm haz) hwv) hzw)
    · left
      refine ⟨P.p (P.e-1),hprev,?_⟩
      intro z hz
      by_cases hp : OnPath P z
      · exact terminal_neighbor_on_path P z hz hp
      · exact False.elim (hzextra ⟨z,hz,hp⟩)
  · exact Or.inl (terminal_leaf_if_all_path P S ht hq hs (by omega) hall hend)

/-- A single selected extra exhausts a one-unit deficit. -/
theorem half_slack_one_extra (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length=P.e+2) (he : 7≤P.e)
    (x : V) (hx : x∈S) (hxp : ¬ OnPath P x) :
    IsLeaf G (P.p P.e) := by
  classical
  have hrow := outside_row_le_one P ht hq x hxp
  have hu := unused_ge P S x hx
  have h := slack_eq P S ht hq hs
  have hother : ∀ y∈S, y≠x → OnPath P y := by
    intro y hy hne
    by_cases hp : OnPath P y
    · exact hp
    · have hr := outside_row_le_one P ht hq y hp
      have hh := unused_ge_two P S x y hx hy (Ne.symm hne)
      omega
  have hnot : P.p P.e ∉ S := by
    intro hm
    have hrow' := (endpoint_row_le_one P (by omega)).2
    have hh := unused_ge_two P S x (P.p P.e) hx hm (fun heq => hxp ⟨P.e,by omega,heq⟩)
    omega
  have hex := exhausted_exact P S ht hq hs hz (by omega)
  obtain ⟨y,hy,hxy⟩ := hs x
  have hyne : y≠x := by intro heq; subst y; exact G.loopless _ hxy
  obtain ⟨i,hi,rfl⟩ := hother y hy hyne
  have hxi : G.adj x (P.p i) := hxy
  have hnever : ∀ j ≤ P.e, j ≠ i → ¬ G.adj x (P.p j) := by
    intro j hj hji haj
    have hh := true_geodesic_extra_unique G hc a P.p P.e x ht hq P.level P.edge
      (fun j hj heq => hxp ⟨j,hj,heq⟩) j i hj hi haj hxi
    exact hji hh
  have hi_ne_end : i≠P.e := by
    intro h'; subst i; exact hnot hy
  obtain ⟨u,hu',heu⟩ := hs (P.p P.e)
  have hune : u≠x := by
    intro heq
    subst u
    exact hnever P.e (by omega) (Ne.symm hi_ne_end) (G.symm heu)
  have hup := terminal_neighbor_on_path P u heu (hother u hu' hune)
  rw [hup] at hu'
  refine ⟨P.p (P.e-1),terminal_prev_edge P (by omega),?_⟩
  intro z hez
  by_cases hzp : OnPath P z
  · exact terminal_neighbor_on_path P z hez hzp
  · have hzne : z≠x := by
      intro heq
      subst z
      exact hnever P.e (by omega) (Ne.symm hi_ne_end) (G.symm hez)
    obtain ⟨w,hw,hzw⟩ := hs z
    have hweq : w=x := by
      by_cases hw' : w=x
      · exact hw'
      · obtain ⟨j,hj,rfl⟩ := hother w hw hw'
        have hh := true_geodesic_extra_unique G hc a P.p P.e z ht hq P.level P.edge
          (fun j hj heq => hzp ⟨j,hj,heq⟩) j P.e hj (by omega) hzw (G.symm hez)
        subst j
        exact False.elim (hnot hw)
    rw [hweq] at hzw
    have hlevel1 := shortest_levels_compatible G hc a _ _ hxi
    have hlevel2 := shortest_levels_compatible G hc a _ _ hzw
    have hlevel3 := shortest_levels_compatible G hc a _ _ hez
    rw [P.level i hi] at hlevel1
    rw [P.level P.e (by omega)] at hlevel3
    have hibound : P.e-3≤i := by omega
    have hicases : i=P.e-3 ∨ i=P.e-2 ∨ i=P.e-1 := by omega
    have hprev := terminal_prev_edge P (by omega)
    have hprev2 := P.edge (P.e-2) (by omega)
    have he2 : P.e-2+1=P.e-1 := by omega
    rw [he2] at hprev2
    have hprev3 := P.edge (P.e-3) (by omega)
    have he3 : P.e-3+1=P.e-2 := by omega
    rw [he3] at hprev3
    rcases hicases with hie | hie | hie
    · rw [hie] at hy hxi
      have hh := exact_coverage_no_two P S (P.e-2) (hex _ (by omega)) _ _ hy hu'
        (G.symm hprev3) hprev2
      have hi' := index_injective P (by omega) (by omega) hh
      omega
    · rw [hie] at hy hxi
      have hh := exact_coverage_no_two P S (P.e-2) (hex _ (by omega)) _ _ hx hu'
        (G.symm hxi) hprev2
      exact False.elim (hxp ⟨P.e-1,by omega,hh⟩)
    · rw [hie] at hxi
      exact False.elim (hq x z (P.p P.e) (P.p (P.e-1))
        (fun heq => hxp ⟨P.e,by omega,heq⟩)
        (fun heq => hzp ⟨P.e-1,by omega,heq⟩)
        (G.symm hzw) (G.symm hez) hprev (G.symm hxi))

/-- The complete forced-terminal-leaf lemma for one unit of coverage deficit. -/
theorem half_slack_forced_leaf (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length=P.e+2) (he : 7≤P.e) :
    ∃ z, IsLeaf G z ∧ P.e-1≤dist G hc a z ∧
      ∃ i≤P.e, dist G hc z (P.p i)≤1 := by
  classical
  by_cases h : ∃ x∈S, ¬ OnPath P x
  · obtain ⟨x,hx,hxp⟩ := h
    refine ⟨P.p P.e,half_slack_one_extra P S ht hq hs hz he x hx hxp,?_,P.e,by omega,?_⟩
    · rw [P.level P.e (by omega)]; omega
    · simp [dist_self]
  · have hall : ∀ x∈S, OnPath P x := by
      intro x hx
      by_cases hp : OnPath P x
      · exact hp
      · exact False.elim (h ⟨x,hx,hp⟩)
    rcases half_slack_all_path_terminal P S ht hq hs hz he hall with hl | ⟨z,haz,hl⟩
    · refine ⟨P.p P.e,hl,?_,P.e,by omega,?_⟩
      · rw [P.level P.e (by omega)]; omega
      · simp [dist_self]
    · have hlevel := shortest_levels_compatible G hc a _ _ haz
      rw [P.level P.e (by omega)] at hlevel
      exact ⟨z,hl,by omega,P.e,by omega,by simp [edge_dist_one G hc (G.symm haz)]⟩

#print axioms terminal_neighbor_on_path
#print axioms terminal_prev_edge
#print axioms terminal_leaf_if_all_path
#print axioms exhausted_exact
#print axioms half_slack_all_path_terminal
#print axioms half_slack_one_extra
#print axioms half_slack_forced_leaf
end TotalDomination
