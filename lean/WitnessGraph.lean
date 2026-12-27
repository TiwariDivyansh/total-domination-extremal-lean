import FullUpper
namespace TotalDomination

/-- The pendant path has L vertices before its attachment. There are r
length-three arms and one length-two arm through short. -/
inductive ThetaVertex (L r : Nat) where
  | tail (i : Fin L)
  | x
  | u
  | short
  | left (i : Fin r)
  | right (i : Fin r)
  deriving DecidableEq

namespace ThetaVertex
variable {L r : Nat}

def adj (odd : Bool) : ThetaVertex L r → ThetaVertex L r → Prop
  | .tail i, .tail j => i.val+1=j.val ∨ j.val+1=i.val
  | .tail i, .short => odd=false ∧ i.val+1=L
  | .short, .tail i => odd=false ∧ i.val+1=L
  | .tail i, .left j => odd=true ∧ i.val+1=L ∧ j.val=0
  | .left j, .tail i => odd=true ∧ i.val+1=L ∧ j.val=0
  | .x, .short => True
  | .short, .x => True
  | .u, .short => True
  | .short, .u => True
  | .x, .left _ => True
  | .left _, .x => True
  | .u, .right _ => True
  | .right _, .u => True
  | .left i, .right j => i=j
  | .right j, .left i => i=j
  | _,_ => False

def graph (L r : Nat) (odd : Bool) : Graph (ThetaVertex L r) where
  adj := adj odd
  symm := by
    intro a b h
    cases a <;> cases b <;> simp [adj,Fin.ext_iff] at * <;> first | assumption | omega
  loopless := by
    intro a h
    cases a <;> simp [adj] at h

theorem triangle_free (L r : Nat) (odd : Bool) : TriangleFree (graph L r odd) := by
  intro a b c hab hbc hca
  cases a <;> cases b <;> cases c <;> simp [graph,adj,Fin.ext_iff] at * <;> (first | omega | contradiction | simp_all)

set_option maxHeartbeats 4000000 in
theorem four_cycle_free (L r : Nat) (odd : Bool) : FourCycleFree (graph L r odd) := by
  intro a b c d hac hbd hab hbc hcd hda
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [graph,adj,Fin.ext_iff] at * <;> (first | omega | contradiction | simp_all)

/-- The theta has an actual simple five-cycle as soon as an arm exists. -/
theorem five_cycle (L r : Nat) (odd : Bool) (hr : 0<r) :
    ∃ a b c d e : ThetaVertex L r,
      ([a,b,c,d,e] : List (ThetaVertex L r)).Nodup ∧
      (graph L r odd).adj a b ∧ (graph L r odd).adj b c ∧
      (graph L r odd).adj c d ∧ (graph L r odd).adj d e ∧ (graph L r odd).adj e a := by
  let j : Fin r := ⟨0,hr⟩
  refine ⟨.x,.short,.u,.right j,.left j,?_⟩
  simp [graph,adj,List.Nodup]

def level (odd : Bool) : ThetaVertex L r → Nat
  | .tail i => i.val
  | .x => L+1
  | .u => if odd then L+2 else L+1
  | .short => if odd then L+2 else L
  | .left j => if odd then (if j.val=0 then L else L+2) else L+2
  | .right j => if odd then (if j.val=0 then L+1 else L+3) else L+2

theorem level_compatible (L r : Nat) (odd : Bool) : LevelCompatible (graph L r odd) (level odd) := by
  intro a b h
  cases odd <;> cases a <;> cases b <;> simp [graph,adj,level] at * <;>
    (try split at *) <;> (try simp_all) <;> (try split at *) <;> (try simp_all [Fin.ext_iff]) <;> omega

#print axioms triangle_free
#print axioms four_cycle_free
#print axioms five_cycle
#print axioms level_compatible
end ThetaVertex
end TotalDomination
