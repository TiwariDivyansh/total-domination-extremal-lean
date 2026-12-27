import AllPathClassification
namespace TotalDomination

def witnessCenter (n : Nat) : Nat := if n%2=0 then n/2 else (n+1)/2

def witnessE (n : Nat) : Nat :=
    let c := witnessCenter n
    if c%4=0 then c-1 else if c%4=1 then c-2 else if c%4=2 then c+1 else c

def witnessM (n : Nat) : Nat :=
    if n%2=0 then (n-witnessE n-3)/2 else (n-witnessE n-4)/2

theorem witness_center_range (n : Nat) (hn : 42≤n) :
    21≤witnessCenter n ∧ witnessCenter n≤(n+1)/2 := by
  unfold witnessCenter
  split <;> omega

/-- Explicit admissible order parameters for either witness family.
This is parameter arithmetic, not yet a graph construction theorem. -/
theorem witness_parameters (n : Nat) (hn : 42≤n) :
    7≤witnessE n ∧ witnessE n%4=3 ∧ 1≤witnessM n ∧
    (if n%2=0 then n=witnessE n+3+2*witnessM n else n=witnessE n+4+2*witnessM n) := by
  have hc := witness_center_range n hn
  have hmod : witnessCenter n%4=0 ∨ witnessCenter n%4=1 ∨ witnessCenter n%4=2 ∨ witnessCenter n%4=3 := by omega
  have he : witnessCenter n-2≤witnessE n ∧ witnessE n≤witnessCenter n+1 ∧ witnessE n%4=3 := by
    rcases hmod with h|h|h|h <;> simp [witnessE,h] <;> omega
  obtain ⟨he1,he2,he3⟩ := he
  unfold witnessM
  by_cases hn2 : n%2=0
  · simp only [hn2,if_true]
    omega
  · simp only [hn2,if_false]
    omega

theorem witness_e_rounding (n : Nat) (hn : 42≤n) :
    (2*(witnessE n : Int)-2*(witnessCenter n : Int))*(2*(witnessE n : Int)-2*(witnessCenter n : Int))
      = squareCorrection (2*(witnessCenter n : Int)) := by
  have hc := witness_center_range n hn
  let c := witnessCenter n
  have hmod : c%4=0 ∨ c%4=1 ∨ c%4=2 ∨ c%4=3 := by omega
  have h0 : 21≤c := hc.1
  change (2*(witnessE n : Int)-2*(c : Int))*(2*(witnessE n : Int)-2*(c : Int)) = squareCorrection (2*(c : Int))
  unfold witnessE
  change (2*((if c%4=0 then c-1 else if c%4=1 then c-2 else if c%4=2 then c+1 else c) : Nat)-2*(c : Int))*
    (2*((if c%4=0 then c-1 else if c%4=1 then c-2 else if c%4=2 then c+1 else c) : Nat)-2*(c : Int)) = _
  rcases hmod with h | h | h | h
  · have hm : (2*(c : Int))%8=0 := by omega
    have heq : 2*((c-1 : Nat) : Int)-2*(c : Int) = -2 := by omega
    simp only [h,if_true,squareCorrection,hm]
    rw [heq]
    decide
  · have hm : (2*(c : Int))%8=2 := by omega
    have hn0 : c%4≠0 := by omega
    have heq : 2*((c-2 : Nat) : Int)-2*(c : Int) = -4 := by omega
    simp only [h,hn0,if_false,if_true,squareCorrection,hm]
    change (2*((c-2 : Nat) : Int)-2*(c : Int))*(2*((c-2 : Nat) : Int)-2*(c : Int))=16
    rw [heq]
    decide
  · have hm : (2*(c : Int))%8=4 := by omega
    have hn0 : c%4≠0 := by omega
    have hn1 : c%4≠1 := by omega
    have heq : 2*((c+1 : Nat) : Int)-2*(c : Int) = 2 := by omega
    simp only [h,hn0,hn1,if_false,if_true,squareCorrection,hm]
    change (2*((c+1 : Nat) : Int)-2*(c : Int))*(2*((c+1 : Nat) : Int)-2*(c : Int))=4
    rw [heq]
    decide
  · have hm : (2*(c : Int))%8=6 := by omega
    have hn0 : c%4≠0 := by omega
    have hn1 : c%4≠1 := by omega
    have hn2 : c%4≠2 := by omega
    have heq : 2*(c : Int)-2*(c : Int) = 0 := by omega
    simp only [hn0,hn1,hn2,if_false,squareCorrection,hm]
    rw [heq]
    decide

#print axioms witness_center_range
#print axioms witness_parameters
#print axioms witness_e_rounding
end TotalDomination
