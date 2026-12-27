import OneExtraHigh
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

theorem shortest_predecessor (x : V) (hx : 0<dist G hc a x) :
    ∃ q, G.adj x q ∧ dist G hc a q+1=dist G hc a x := by
  have hw := WalkLen.reverse G (dist_shortest G hc a x).1
  generalize heq : dist G hc a x = d at hw hx
  cases hw with
  | nil => omega
  | @cons x q a l had hrest =>
    refine ⟨q,had,?_⟩
    have hupper := (dist_shortest G hc a q).2 _ (WalkLen.reverse G hrest)
    have hl := shortest_levels_compatible G hc a _ _ had
    omega

/-- Three distinct reserved vertices of total deficiency at least four;
an injection from zero-deficiency vertices into other positive-deficiency
vertices implies the manuscript's k+5 lower bound. -/
theorem reserved_three_pair_bound (E : List V) (hn : E.Nodup) (D : V→Nat)
    (x z q : V) (hx : x∈E) (hz : z∈E) (hq : q∈E)
    (hxz : x≠z) (hxq : x≠q) (hzq : z≠q)
    (hDx : 0<D x) (hDz : 0<D z) (hDq : 0<D q)
    (hres : 4≤D x+D z+D q)
    (F : V→V)
    (hpair : ∀ y∈E, D y=0 → F y∈E ∧ 0<D (F y) ∧ F y≠x ∧ F y≠z ∧ F y≠q)
    (hinj : ∀ y∈E, ∀ w∈E, D y=0 → D w=0 → F y=F w → y=w) :
    E.length+5≤2*(E.map D).sum := by
  classical
  let E1 := E.erase x
  let E2 := E1.erase z
  let E3 := E2.erase q
  have hn1 := hn.erase x
  have hn2 := hn1.erase z
  have hn3 := hn2.erase q
  have hz1 : z∈E1 := (List.Nodup.mem_erase_iff hn).mpr ⟨Ne.symm hxz,hz⟩
  have hq1 : q∈E1 := (List.Nodup.mem_erase_iff hn).mpr ⟨Ne.symm hxq,hq⟩
  have hq2 : q∈E2 := (List.Nodup.mem_erase_iff hn1).mpr ⟨Ne.symm hzq,hq1⟩
  have hlen1 := erase_length_plus_one E x hx
  have hlen2 := erase_length_plus_one E1 z hz1
  have hlen3 := erase_length_plus_one E2 q hq2
  change E1.length+1=E.length at hlen1
  change E2.length+1=E1.length at hlen2
  change E3.length+1=E2.length at hlen3
  have hsum1 := erase_sum E D x hx
  have hsum2 := erase_sum E1 D z hz1
  have hsum3 := erase_sum E2 D q hq2
  change (E.map D).sum=D x+(E1.map D).sum at hsum1
  change (E1.map D).sum=D z+(E2.map D).sum at hsum2
  change (E2.map D).sum=D q+(E3.map D).sum at hsum3
  have hm3 : ∀ y, y∈E3 ↔ y∈E ∧ y≠x ∧ y≠z ∧ y≠q := by
    intro y
    change y∈E2.erase q ↔ _
    rw [List.Nodup.mem_erase_iff hn2]
    change y≠q ∧ y∈E1.erase z ↔ _
    rw [List.Nodup.mem_erase_iff hn1]
    change y≠q ∧ y≠z ∧ y∈E.erase x ↔ _
    rw [List.Nodup.mem_erase_iff hn]
    constructor
    · rintro ⟨hq,hz,hx,hm⟩; exact ⟨hm,hx,hz,hq⟩
    · rintro ⟨hm,hx,hz,hq⟩; exact ⟨hq,hz,hx,hm⟩
  let Far := E3.filter (fun y => decide (D y=0))
  let Near := E3.filter (fun y => decide (0<D y))
  have hnFar : Far.Nodup := List.Sublist.nodup List.filter_sublist hn3
  have hFar : ∀ y, y∈Far ↔ y∈E3 ∧ D y=0 := by intro y; simp [Far,List.mem_filter]
  have hNear : ∀ y, y∈Near ↔ y∈E3 ∧ 0<D y := by intro y; simp [Near,List.mem_filter]
  have hpair' : ∀ y∈Far, F y∈Near := by
    intro y hy
    obtain ⟨hy3,hy0⟩ := (hFar y).mp hy
    obtain ⟨hyE,_,_,_⟩ := (hm3 y).mp hy3
    obtain ⟨hF,hFD,hFx,hFz,hFq⟩ := hpair y hyE hy0
    exact (hNear (F y)).mpr ⟨(hm3 _).mpr ⟨hF,hFx,hFz,hFq⟩,hFD⟩
  have hinj' : ∀ y∈Far, ∀ w∈Far, F y=F w → y=w := by
    intro y hy w hw h
    obtain ⟨hy3,hy0⟩ := (hFar y).mp hy
    obtain ⟨hw3,hw0⟩ := (hFar w).mp hw
    exact hinj y ((hm3 y).mp hy3).1 w ((hm3 w).mp hw3).1 hy0 hw0 h
  have hcard := injective_list_map_length_le Far Near hnFar F hpair' hinj'
  have hsplit : Far.length+Near.length=E3.length := by
    have hh := count_complement E3 (fun y => decide (D y=0))
    have heq : (fun y => !decide (D y=0)) = (fun y => decide (0<D y)) := by
      funext y
      by_cases h : D y=0
      · have h' : ¬0<D y := by omega
        simp [h,h']
      · have h' : 0<D y := by omega
        simp [h,h']
    rw [heq, List.countP_eq_length_filter, List.countP_eq_length_filter] at hh
    exact hh
  have hsumNear : Near.length≤(E3.map D).sum := by
    have hh := list_sum_mono_nat E3 (fun y => if decide (0<D y) then 1 else 0) D (by
      intro y _
      by_cases h : 0<D y
      · simp [h]; omega
      · simp [h])
    rw [sum_indicator,List.countP_eq_length_filter] at hh
    exact hh
  omega

#print axioms shortest_predecessor
#print axioms reserved_three_pair_bound
end TotalDomination
