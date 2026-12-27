import WitnessDistance
namespace TotalDomination

theorem finRange_mem (n : Nat) (i : Fin n) : i∈List.finRange n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.finRange_succ]
    induction i using Fin.cases with
    | zero => simp
    | succ j => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,ih j,rfl⟩)

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨?_,nodup_map_inj_on _ Fin.succ ih (fun i _ j _ h => Fin.succ_inj.mp h)⟩
    intro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    have he := congrArg Fin.val hi
    simp at he

theorem finRange_val (n : Nat) : (List.finRange n).map Fin.val=List.range n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.finRange_succ,List.range_succ_eq_map,List.map_cons,List.map_map,←ih,List.map_map]
    rfl

theorem period_count (n : Nat) :
    (List.range n).countP (fun i => decide (i%4=1 ∨ i%4=2)) =
    2*(n/4)+(if n%4=2 then 1 else if n%4=3 then 2 else 0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih,List.countP_cons]
    have hm : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases hm with h|h|h|h
    · have h' : (n+1)%4=1 := by omega
      simp [h,h']; omega
    · have h' : (n+1)%4=2 := by omega
      simp [h,h']; omega
    · have h' : (n+1)%4=3 := by omega
      simp [h,h']; omega
    · have h' : (n+1)%4=0 := by omega
      simp [h,h']; omega

namespace ThetaVertex
variable {L r : Nat}
def vertices (L r : Nat) : List (ThetaVertex L r) :=
  ((List.finRange L).map .tail) ++ [.x,.u,.short] ++
  ((List.finRange r).map .left) ++ ((List.finRange r).map .right)

theorem vertices_length (L r : Nat) : (vertices L r).length=L+3+2*r := by
  simp [vertices]
  omega

theorem vertices_all (L r : Nat) (y : ThetaVertex L r) : y∈vertices L r := by
  cases y <;> simp [vertices,List.mem_map,finRange_mem]

theorem vertices_nodup (L r : Nat) : (vertices L r).Nodup := by
  unfold vertices
  apply nodup_append_disjoint
  · apply nodup_append_disjoint
    · apply nodup_append_disjoint
      · exact nodup_map_inj_on _ ThetaVertex.tail (finRange_nodup L) (by intro i hi j hj h; injection h)
      · simp [List.Nodup]
      · intro v hv h
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
        simp at h
    · exact nodup_map_inj_on _ ThetaVertex.left (finRange_nodup r) (by intro i hi j hj h; injection h)
    · intro v hv h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      simp [List.mem_map] at hv
  · exact nodup_map_inj_on _ ThetaVertex.right (finRange_nodup r) (by intro i hi j hj h; injection h)
  · intro v hv h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    simp [List.mem_map] at hv

def selected : ThetaVertex L r → Bool
  | .tail i => decide (i.val%4=1 ∨ i.val%4=2)
  | .x | .u | .short => true
  | _ => false

def tds (L r : Nat) : List (ThetaVertex L r) := (vertices L r).filter selected

theorem tds_mem (y : ThetaVertex L r) : y∈tds L r ↔ selected y=true := by
  simp [tds,List.mem_filter,vertices_all]

theorem tds_nodup (L r : Nat) : (tds L r).Nodup :=
  List.Sublist.nodup List.filter_sublist (vertices_nodup L r)

theorem tds_length (L r : Nat) (hL : L%4=0 ∨ L%4=1) :
    (tds L r).length=2*(L/4)+3 := by
  unfold tds
  rw [←List.countP_eq_length_filter]
  simp only [vertices,List.countP_append,List.countP_map]
  have htail : (List.finRange L).countP (selected ∘ @ThetaVertex.tail L r) =
      (List.range L).countP (fun i => decide (i%4=1 ∨ i%4=2)) := by
    rw [←finRange_val,List.countP_map]
    rfl
  rw [htail,period_count]
  have hleft : (List.finRange r).countP (selected ∘ @ThetaVertex.left L r)=0 := by simp [Function.comp_def,selected,List.countP_eq_length_filter]
  have hright : (List.finRange r).countP (selected ∘ @ThetaVertex.right L r)=0 := by simp [Function.comp_def,selected,List.countP_eq_length_filter]
  rw [hleft,hright]
  have hc : ([.x,.u,.short] : List (ThetaVertex L r)).countP selected=3 := by rfl
  rw [hc]
  rcases hL with h|h <;> simp [h]

/-- The same selected theta hubs and periodic tail cover both families. -/
theorem tds_dominates (odd : Bool) (hL : 2≤L) (hmod : if odd then L%4=0 else L%4=1) :
    TotalDominates (graph L r odd) (tds L r) := by
  intro y
  cases y with
  | x => exact ⟨.short,(tds_mem _).mpr rfl,by simp [graph,adj]⟩
  | u => exact ⟨.short,(tds_mem _).mpr rfl,by simp [graph,adj]⟩
  | short => exact ⟨.x,(tds_mem _).mpr rfl,by simp [graph,adj]⟩
  | left j => exact ⟨.x,(tds_mem _).mpr rfl,by simp [graph,adj]⟩
  | right j => exact ⟨.u,(tds_mem _).mpr rfl,by simp [graph,adj]⟩
  | tail i =>
    have hi := i.isLt
    by_cases h : i.val%4=0 ∨ i.val%4=1
    · by_cases hh : i.val+1<L
      · let j : Fin L := ⟨i.val+1,hh⟩
        refine ⟨.tail j,(tds_mem _).mpr ?_,by simp [graph,adj,j]⟩
        simp [selected,j]
        omega
      · cases odd
        · exact ⟨.short,(tds_mem _).mpr rfl,by simp [graph,adj]; omega⟩
        · simp at hmod
          omega
    · have hip : 0<i.val := by omega
      let j : Fin L := ⟨i.val-1,by omega⟩
      refine ⟨.tail j,(tds_mem _).mpr ?_,by simp [graph,adj,j]; omega⟩
      simp [selected,j]
      omega

theorem minimum_degree_singleton (odd : Bool) (hL : 2≤L) (hr : 0<r) (hc : Connected (graph L r odd)) :
    minimumDegreeVertices (graph L r odd) (vertices L r) = [root (by omega : 0<L)] := by
  have hn : 2≤(vertices L r).length := by rw [vertices_length]; omega
  let a : ThetaVertex L r := root (by omega : 0<L)
  have hl : IsLeaf (graph L r odd) a := (leaf_iff odd hL hr a).mpr rfl
  have hiff := min_degree_iff_leaf hc (vertices L r) (vertices_nodup L r) (vertices_all L r) hn ⟨a,hl⟩
  have hn' := A_nodup (G:=graph L r odd) (vertices L r) (vertices_nodup L r)
  have ha : a∈minimumDegreeVertices (graph L r odd) (vertices L r) := (hiff a).mpr hl
  have hsame : ∀ y∈minimumDegreeVertices (graph L r odd) (vertices L r), y=a := by
    intro y hy
    exact (leaf_iff odd hL hr y).mp ((hiff y).mp hy)
  have hp := perm_of_nodup_members (minimumDegreeVertices (graph L r odd) (vertices L r)) [a] hn' (by simp) (by
    intro y
    constructor
    · intro hy; simp [hsame y hy]
    · intro hy; simp at hy; simpa [hy] using ha)
  have hh := hp.length_eq
  have hlen : (minimumDegreeVertices (graph L r odd) (vertices L r)).length=1 := by simpa using hh
  obtain ⟨z,hz⟩ := List.length_eq_one.mp hlen
  rw [hz] at hsame
  have he := hsame z (by simp)
  rw [hz,he]

#print axioms finRange_mem
#print axioms finRange_nodup
#print axioms finRange_val
#print axioms period_count
#print axioms vertices_length
#print axioms vertices_all
#print axioms vertices_nodup
#print axioms tds_mem
#print axioms tds_nodup
#print axioms tds_length
#print axioms tds_dominates
#print axioms minimum_degree_singleton
end ThetaVertex
end TotalDomination
