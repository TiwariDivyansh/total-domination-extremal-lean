import Lean
namespace TotalDomination
/-- Eight times the exact constructed extremal loss times n-1. -/
def bound8 (n : Nat) : Int :=
  (if n % 2 = 0 then 8 else 10) * ((n : Int)-1) +
  ([12,33,24,21,12,17,8,21] : List Int)[n%8]!

def minprod (n lo hi : Int) : Int :=
  min (lo*(n-1-lo)) (hi*(n-1-hi))

/-- Pure integer form of the finite arithmetic screening conditions.
This is a certificate for the numeric screening procedure, not a graph enumeration. -/
def screen (N E S : Nat) : Bool := Id.run do
  if (E+1+S)%2 ≠ 0 then return true
  if S = 0 && E%4 ≠ 3 then return true
  let n : Int := N
  let e : Int := E
  let s : Int := S
  let k := n-e-1
  let B := bound8 N
  let q := B - 4*s*(n-1) - (2*e-n)*(2*e-n)
  if q < 0 then return true
  let D := q/8
  if E < 7 then return false
  if S = 2 then
    if N%2 = 0 then
      if D > 3 || k-1 ≤ D || k ≤ 2*D || k+5 ≤ 2*D then return false
    else if k-1 ≤ D then return false
    let lo := max 1 (e-D)
    return decide (8*(minprod n lo e-2*D-4*n-4*k) > 2*B)
  else
    let f := if S=0 then e*(n-1-e)-2*D-2*k else
      minprod n (e-1) e-2*D-2*n-4*k
    let c : Int := if S=0 then 2 else 4
    return (List.range (E-1)).any fun H =>
      let h : Int := H+1
      let high := minprod n h e-2*D-c*n-c*k
      let near := D/(e-h+1)
      decide (8*high > B ∧ 8*f > (near+2)*B)

def orderPass (n : Nat) : Bool :=
  (List.range (n-1)).all fun e =>
    (List.range 3).all fun s => screen n (e+1) s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem finite_threshold_58_to_77 :
    (List.range 20).all (fun i => orderPass (58+i)) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem finite_even_42_to_56 :
    (List.range 8).all (fun i => orderPass (42+2*i)) = true := by decide

#print axioms finite_even_42_to_56
#print axioms finite_threshold_58_to_77
end TotalDomination
