import TwoExtraHigh
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

theorem classification_two_end (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (S : List V) (C : TwoExtra P S) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hLeaf : ∀ x, x≠a → ¬IsLeaf G x) (hj : C.j=P.e) :
    DeficiencyAlternatives (P.e : Int) ((extras P vertices).length : Int) (deficiency P vertices : Int) := by
  have had := two_extra_nonadj_impossible P C ht hq hs hsl he hLeaf
  obtain ⟨hi,hw,hnu,hemod,hshape⟩ := two_extra_end_geometry P C ht hq hs hsl he had hj
  have hxw : G.adj C.x (P.p (P.e-2)) := hi ▸ C.xe
  have hve : G.adj C.v (P.p P.e) := hj ▸ C.ve
  have hl1 := level_adj_path P (i:=P.e-2) (by omega) hxw
  have hl2 := level_adj_path P (i:=P.e) (by omega) hve
  have hl3 := shortest_levels_compatible G hc a _ _ had
  have hm := P.maximal C.v
  have hcase : dist G hc a C.v=P.e-1 ∨ (dist G hc a C.x=P.e-1 ∧ dist G hc a C.v=P.e) := by omega
  rcases hcase with h|⟨hx,hv'⟩
  · have hh := two_extra_end_low_bound P C vertices hv hall ht hq hs he hLeaf had hi hj hemod hshape h
    exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
  · obtain ⟨hk,hD⟩ := two_extra_high_matching P C vertices hv hall ht hq hs he hemod hLeaf had hi hj hshape hx hv'
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)

theorem classification_two_noend (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (S : List V) (C : TwoExtra P S) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hLeaf : ∀ x, x≠a → ¬IsLeaf G x) (hi : C.i≠P.e) (hj : C.j≠P.e)
    (z : V) (hzp : ¬OnPath P z) (hez : G.adj (P.p P.e) z) (hzx : G.adj z C.x) :
    DeficiencyAlternatives (P.e : Int) ((extras P vertices).length : Int) (deficiency P vertices : Int) := by
  have had := two_extra_nonadj_impossible P C ht hq hs hsl he hLeaf
  obtain ⟨hi',hj',hemod,hshape⟩ := two_extra_noend_geometry P C ht hq hs hsl he hi hj z hzp hez hzx
  have hh := two_extra_noend_bound P C vertices hv hall ht hq hs he hLeaf had hi' hj' hshape z hzp hez hzx
  exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))

theorem classification_two_extra (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (S : List V) (C : TwoExtra P S) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hLeaf : ∀ x, x≠a → ¬IsLeaf G x) :
    DeficiencyAlternatives (P.e : Int) ((extras P vertices).length : Int) (deficiency P vertices : Int) := by
  by_cases hj : C.j=P.e
  · exact classification_two_end P vertices hv hall S C ht hq hs hsl he hLeaf hj
  · by_cases hi : C.i=P.e
    · exact classification_two_end P vertices hv hall S (TwoExtra.swap P C) ht hq hs hsl he hLeaf hi
    · obtain ⟨z,hzp,hez,hzx⟩ := two_extra_terminal_witness P C ht hq hs hsl he hLeaf
      rcases hzx with h|h
      · exact classification_two_noend P vertices hv hall S C ht hq hs hsl he hLeaf hi hj z hzp hez h
      · exact classification_two_noend P vertices hv hall S (TwoExtra.swap P C) ht hq hs hsl he hLeaf hj hi z hzp hez h

/-- Complete graph-level structural classification at slack one.
No case hypotheses are assumed beyond those of the manuscript lemma. -/
theorem classification_full (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length=P.e+3) (he : 7≤P.e)
    (hLeaf : ∀ x, x≠a → ¬IsLeaf G x) :
    DeficiencyAlternatives (P.e : Int) ((extras P vertices).length : Int) (deficiency P vertices : Int) := by
  classical
  by_cases h0 : ∀ y∈S, OnPath P y
  · exact classification_all_path P vertices hv hall S ht hq hs hsl he hLeaf h0
  · have hX : ∃ x∈S, ¬OnPath P x := by
      by_cases h : ∃ x∈S, ¬OnPath P x
      · exact h
      · exact False.elim (h0 (fun y hy => Classical.byContradiction (fun hn => h ⟨y,hy,hn⟩)))
    obtain ⟨x,hx,hxp⟩ := hX
    by_cases h1 : ∀ y∈S, y≠x → OnPath P y
    · obtain ⟨C⟩ := one_extra_exists P S hs x hx hxp h1
      exact classification_one_extra P C vertices hv hall ht hq hs hsl he hLeaf
    · have hV : ∃ v∈S, v≠x ∧ ¬OnPath P v := by
        by_cases h : ∃ v∈S, v≠x ∧ ¬OnPath P v
        · exact h
        · exact False.elim (h1 (fun y hy hne => Classical.byContradiction (fun hn => h ⟨y,hy,hne,hn⟩)))
      obtain ⟨v,hv',hvx,hvp⟩ := hV
      have hothers : ∀ y∈S, y≠x → y≠v → OnPath P y := by
        intro y hy hyx hyv
        by_cases h : OnPath P y
        · exact h
        · exfalso
          have h1 := outside_row_le_one P ht hq x hxp
          have h2 := outside_row_le_one P ht hq v hvp
          have h3 := outside_row_le_one P ht hq y h
          have hh := slack_eq P S ht hq hs
          have hU := three_mem_sum_le S (fun y => 2-rowCount G P.p P.e y) x v y hx hv' hy (Ne.symm hvx) (Ne.symm hyx) (Ne.symm hyv)
          change (2-rowCount G P.p P.e x)+(2-rowCount G P.p P.e v)+(2-rowCount G P.p P.e y)≤unused P S at hU
          omega
      obtain ⟨C⟩ := two_extra_exists P S ht hq hs hsl x v hx hv' (Ne.symm hvx) hxp hvp hothers
      exact classification_two_extra P vertices hv hall S C ht hq hs hsl he hLeaf

#print axioms classification_two_end
#print axioms classification_two_noend
#print axioms classification_two_extra
#print axioms classification_full
end TotalDomination
