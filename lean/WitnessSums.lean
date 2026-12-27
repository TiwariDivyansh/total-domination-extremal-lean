import WitnessLists
import WitnessArithmetic
namespace TotalDomination
namespace ThetaVertex
variable {L r : Nat}

/-- Exact sums of the two long-arm levels in the odd family, where arm zero
is the attachment arm. The usual levels are reduced by two on that arm. -/
theorem odd_left_sum (L r : Nat) (hr : 0<r) :
    ((List.finRange r).map (fun j => level true (.left j : ThetaVertex L r))).sum+2=(L+2)*r := by
  let j0 : Fin r := ⟨0,hr⟩
  let f : Fin r→Nat := fun j => level true (.left j : ThetaVertex L r)
  let g : Fin r→Nat := fun j => if j=j0 then 2 else 0
  have hpoint : ∀ j : Fin r, f j+g j=L+2 := by
    intro j
    by_cases h : j=j0
    · subst j
      simp [f,g,level,j0]
    · have h' : j.val≠0 := by intro hh; exact h (Fin.ext hh)
      simp [f,g,level,h,h']
  have hsum := sum_map_add (List.finRange r) f g
  have heq : (List.finRange r).map (fun j => f j+g j) = (List.finRange r).map (fun _ => L+2) := by
    apply List.map_congr_left
    intro a _
    exact hpoint a
  rw [heq,list_sum_const_nat,List.length_finRange] at hsum
  have hcnt := count_eq_one_of_mem (List.finRange r) (finRange_nodup r) j0 (finRange_mem r j0)
  have hg : ((List.finRange r).map g).sum=2 := by
    have hm : (List.finRange r).map g = (List.finRange r).map (fun j => 2*(if decide (j=j0) then 1 else 0)) := by
      apply List.map_congr_left
      intro j _
      by_cases h : j=j0 <;> simp [g,h]
    rw [hm,list_sum_mul_nat,sum_indicator,hcnt]
  change ((List.finRange r).map f).sum+2=(L+2)*r
  omega

theorem odd_right_sum (L r : Nat) (hr : 0<r) :
    ((List.finRange r).map (fun j => level true (.right j : ThetaVertex L r))).sum+2=(L+3)*r := by
  have hleft := odd_left_sum L r hr
  have heq : ((List.finRange r).map (fun j => level true (.right j : ThetaVertex L r))) =
      (List.finRange r).map (fun j => level true (.left j : ThetaVertex L r)+1) := by
    apply List.map_congr_left
    intro j _
    by_cases h : j.val=0 <;> simp [level,h] <;> omega
  rw [heq,sum_map_add,list_sum_const_nat,List.length_finRange]
  have hm : (L+3)*r=(L+2)*r+r := by simp [Nat.add_mul] <;> omega
  omega

/-- Exact root distance sums in both theta families. -/
theorem root_sum_even (L r : Nat) (hL : 0<L) (hr : 0<r) (hc : Connected (graph L r false)) :
    2*rootSum (G:=graph L r false) (hc:=hc) (vertices L r) (root hL)+L =
    L*L+2*(3*L+2)+4*r*(L+2) := by
  have hm : (vertices L r).map (dist (graph L r false) hc (root hL)) = (vertices L r).map (level false) := by
    apply List.map_congr_left
    intro y _
    exact dist_from_root false hL hr hc y
  unfold rootSum
  rw [hm]
  simp only [vertices,List.map_append,sum_append_nat,List.map_map]
  have htail : (List.finRange L).map (level false ∘ @ThetaVertex.tail L r)=List.range L := finRange_val L
  rw [htail]
  have hleft : (level false ∘ @ThetaVertex.left L r) = fun _ => L+2 := rfl
  have hright : (level false ∘ @ThetaVertex.right L r) = fun _ => L+2 := rfl
  rw [hleft,hright]
  simp only [list_sum_const_nat,List.length_finRange]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,level,Bool.false_eq_true,if_false,Nat.add_zero]
  have hh := range_sum_twice L
  have hp : 4*r*(L+2)=4*((L+2)*r) := by ac_rfl
  rw [hp]
  omega

theorem root_sum_odd (L r : Nat) (hL : 0<L) (hr : 0<r) (hc : Connected (graph L r true)) :
    2*rootSum (G:=graph L r true) (hc:=hc) (vertices L r) (root hL)+L =
    L*L+6*L+2+2*r*(2*L+5) := by
  have hm : (vertices L r).map (dist (graph L r true) hc (root hL)) = (vertices L r).map (level true) := by
    apply List.map_congr_left
    intro y _
    exact dist_from_root true hL hr hc y
  unfold rootSum
  rw [hm]
  simp only [vertices,List.map_append,sum_append_nat,List.map_map]
  have htail : (List.finRange L).map (level true ∘ @ThetaVertex.tail L r)=List.range L := finRange_val L
  rw [htail]
  have hl := odd_left_sum L r hr
  have hri := odd_right_sum L r hr
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,level,if_true,Nat.add_zero]
  have hh := range_sum_twice L
  have hp : 2*r*(2*L+5)=2*((L+2)*r)+2*((L+3)*r) := by
    simp only [Nat.mul_add,Nat.add_mul]
    simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    simp only [←Nat.mul_assoc]
    omega
  rw [hp]
  exact (by change 2*((((List.range L).sum+(L+1+(L+2+(L+2))))+((List.finRange r).map (fun j => level true (.left j : ThetaVertex L r))).sum)+((List.finRange r).map (fun j => level true (.right j : ThetaVertex L r))).sum)+L = _; omega)

#print axioms odd_left_sum
#print axioms odd_right_sum
#print axioms root_sum_even
#print axioms root_sum_odd
end ThetaVertex
end TotalDomination
