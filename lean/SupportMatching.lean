import OneExtraConfig
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

/-- Adjacent unselected vertices cannot have equal or adjacent selected supports.
Their supports are at most three apart in level. -/
theorem support_edge_restrictions (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    {y z s t : V} (hy : y∉S) (hz : z∉S) (hs : s∈S) (htm : t∈S)
    (hys : G.adj y s) (hzt : G.adj z t) (hyz : G.adj y z) :
    s≠t ∧ ¬G.adj s t ∧ dist G hc a s≤dist G hc a t+3 ∧ dist G hc a t≤dist G hc a s+3 := by
  have hl1 := shortest_levels_compatible G hc a _ _ hys
  have hl2 := shortest_levels_compatible G hc a _ _ hzt
  have hl3 := shortest_levels_compatible G hc a _ _ hyz
  refine ⟨?_,?_,by omega,by omega⟩
  · intro h; subst t; exact (common_support_forbids_edge G ht y z s hys hzt) hyz
  · intro h
    exact (adjacent_supports_forbid_edge G hq y z s t
      (fun h => hy (h ▸ htm)) (fun h => hz (h ▸ hs)) hys hzt h) hyz

theorem periodic_indices_gap_three (i j : Nat)
    (hi : i%4=1 ∨ i%4=2) (hj : j%4=1 ∨ j%4=2)
    (hd : i≠j) (h1 : i+1≠j) (h2 : j+1≠i)
    (h3 : i≤j+3) (h4 : j≤i+3) : i+3=j ∨ j+3=i := by omega

theorem matching_list_even (R : List V) (hnd : R.Nodup)
    (hE : ∀ y∈R, ∃ z∈R, G.adj y z)
    (hU : ∀ y∈R, ∀ z∈R, ∀ w∈R, G.adj y z → G.adj y w → z=w) :
    R.length%2=0 := by
  classical
  let F : V→V := fun y => if hy : y∈R then Classical.choose (hE y hy) else y
  have hF : ∀ y∈R, F y∈R ∧ G.adj y (F y) := by
    intro y hy
    simp only [F,hy,dif_pos]
    exact Classical.choose_spec (hE y hy)
  have hmem : ∀ y∈R, F y∈R := fun y hy => (hF y hy).1
  have hInv : ∀ y∈R, F (F y)=y := by
    intro y hy
    have hh := hF y hy
    have hh' := hF (F y) hh.1
    exact hU (F y) hh.1 (F (F y)) hh'.1 y hy hh'.2 (G.symm hh.2)
  have hne : ∀ y∈R, F y≠y := by
    intro y hy h
    have hh := (hF y hy).2
    rw [h] at hh
    exact G.loopless y hh
  exact involution_even R hnd F hmem hInv hne

/-- Matching of unselected vertices from a unique support, closure, and
uniqueness of allowable partner supports. -/
theorem support_matching_even (R S : List V) (hnd : R.Nodup)
    (hq : FourCycleFree G) (hs : TotalDominates G S)
    (hdis : ∀ y∈R, y∉S) (hLeaf : ∀ y∈R, ¬IsLeaf G y)
    (hUnique : ∀ y∈R, ∀ s∈S, ∀ t∈S, G.adj y s → G.adj y t → s=t)
    (hClose : ∀ y∈R, ∀ z, G.adj y z → z∉S → z∈R)
    (Allowed : V→V→Prop)
    (hAllowed : ∀ y∈R, ∀ z∈R, ∀ s∈S, ∀ t∈S, G.adj y s → G.adj z t → G.adj y z → Allowed s t)
    (hPair : ∀ s∈S, ∀ t∈S, ∀ u∈S, Allowed s t → Allowed s u → t=u) :
    R.length%2=0 := by
  apply matching_list_even R hnd
  · intro y hy
    obtain ⟨s,hsm,hys⟩ := hs y
    obtain ⟨z,hyz,hzne⟩ := leaf_or_second_neighbor y s hys (hLeaf y hy)
    have hzn : z∉S := fun h => hzne (hUnique y hy z h s hsm hyz hys)
    exact ⟨z,hClose y hy z hyz hzn,hyz⟩
  · intro y hy z hz w hw hyz hyw
    obtain ⟨s,hsm,hys⟩ := hs y
    obtain ⟨t,htm,hzt⟩ := hs z
    obtain ⟨u,hum,hwu⟩ := hs w
    have heq := hPair s hsm t htm u hum (hAllowed y hy z hz s hsm t htm hys hzt hyz)
      (hAllowed y hy w hw s hsm u hum hys hwu hyw)
    subst u
    classical
    by_cases h : z=w
    · exact h
    · exact False.elim (one_neighbor_per_support G hq y z w t (fun h => hdis y hy (h ▸ htm)) h hyz hyw hzt hwu)

/-- Count finite lists by inclusion when the first list is duplicate-free. -/
theorem nodup_subset_length_le {A : Type u} (xs ys : List A) (hn : xs.Nodup)
    (hm : ∀ x∈xs, x∈ys) : xs.length≤ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hm' := hm x (by simp)
    let zs := ys.erase x
    have hmem : ∀ y∈xs, y∈zs := by
      intro y hy
      have hne : y≠x := fun h => (List.nodup_cons.mp hn).1 (h ▸ hy)
      have hy' := hm y (List.mem_cons_of_mem x hy)
      -- Erasing x cannot remove a distinct y, regardless of duplicate y.
      exact (List.mem_erase_of_ne hne).mpr hy'
    have hh := ih zs (List.nodup_cons.mp hn).2 hmem
    have hlen := erase_length_plus_one ys x hm'
    change zs.length+1=ys.length at hlen
    simp only [List.length_cons]
    omega

theorem injective_list_map_length_le {A : Type u} (xs ys : List A) (hn : xs.Nodup)
    (f : A→A) (hm : ∀ x∈xs, f x∈ys) (hi : ∀ x∈xs, ∀ y∈xs, f x=f y → x=y) :
    xs.length≤ys.length := by
  have hnd := nodup_map_inj_on xs f hn hi
  have h := nodup_subset_length_le (xs.map f) ys hnd (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hm x hx)
  simpa using h

#print axioms support_edge_restrictions
#print axioms periodic_indices_gap_three
#print axioms matching_list_even
#print axioms support_matching_even
#print axioms nodup_subset_length_le
#print axioms injective_list_map_length_le
end TotalDomination
