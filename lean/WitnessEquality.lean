import WitnessSums
namespace TotalDomination
namespace ThetaVertex
variable {L r : Nat}

theorem even_layer_identity (L r : Nat) (hL : 0<L) (hr : 0<r) (hc : Connected (graph L r false)) :
    let N : Int := L+3+2*(r : Int)
    let e : Int := L+2
    let Q : Int := rootSum (G:=graph L r false) (hc:=hc) (vertices L r) (root hL)
    2*Q=e*(e+1)+2*(N-e-1)*e-2 := by
  dsimp
  let l : Int := L
  let R : Int := r
  let Q : Int := rootSum (G:=graph L r false) (hc:=hc) (vertices L r) (root hL)
  have hh := congrArg Int.ofNat (root_sum_even L r hL hr hc)
  simp only [Int.ofNat_add,Int.ofNat_mul] at hh
  change 2*Q+l=l*l+2*(3*l+2)+4*R*(l+2) at hh
  change 2*Q=(l+2)*(l+2+1)+2*(l+3+2*R-(l+2)-1)*(l+2)-2
  have he : l+3+2*R-(l+2)-1=2*R := by omega
  rw [he]
  simp only [Int.mul_add,Int.add_mul]
  simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [←Int.mul_assoc]
  simp only [Int.mul_add,Int.add_mul] at hh
  simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at hh
  simp only [←Int.mul_assoc] at hh
  omega

theorem odd_layer_identity (L r : Nat) (hL : 0<L) (hr : 0<r) (hc : Connected (graph L r true)) :
    let N : Int := L+3+2*(r : Int)
    let e : Int := L+3
    let Q : Int := rootSum (G:=graph L r true) (hc:=hc) (vertices L r) (root hL)
    2*Q=e*(e+1)+2*(N-e-1)*e-2*((r : Int)+2) := by
  dsimp
  let l : Int := L
  let R : Int := r
  let Q : Int := rootSum (G:=graph L r true) (hc:=hc) (vertices L r) (root hL)
  have hh := congrArg Int.ofNat (root_sum_odd L r hL hr hc)
  simp only [Int.ofNat_add,Int.ofNat_mul] at hh
  change 2*Q+l=l*l+6*l+2+2*R*(2*l+5) at hh
  change 2*Q=(l+3)*(l+3+1)+2*(l+3+2*R-(l+3)-1)*(l+3)-2*(R+2)
  have he : l+3+2*R-(l+3)-1=2*R-1 := by omega
  rw [he]
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
  simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [←Int.mul_assoc]
  simp only [Int.mul_add,Int.add_mul] at hh
  simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at hh
  simp only [←Int.mul_assoc] at hh
  omega

/-- Candidate witness attains exactly the proposed bound in the even range. -/
theorem even_witness_loss (N : Nat) (hn : 42≤N) (hp : N%2=0)
    (hN : N=L+3+2*r) (he : witnessE N=L+2) (hL : 2≤L) (hr : 0<r)
    (hc : Connected (graph L r false)) :
    ((N : Int)-2)*((N : Int)-2)+8*((N : Int)-1)*((tds L r).length : Int)-
      8*(rootSum (G:=graph L r false) (hc:=hc) (vertices L r) (root (by omega : 0<L)) : Int)=bound8 N := by
  let n : Int := N
  let e : Int := witnessE N
  let t : Int := (tds L r).length
  let Q : Int := rootSum (G:=graph L r false) (hc:=hc) (vertices L r) (root (by omega : 0<L))
  have hparam := witness_parameters N hn
  have hlmod : L%4=1 := by omega
  have ht := tds_length L r (Or.inr hlmod)
  have hsl : 2*t-e-1=2 := by omega
  have hsum := even_layer_identity L r (by omega) hr hc
  dsimp at hsum
  have hn' : n=(L : Int)+3+2*(r : Int) := by omega
  have he' : e=(L : Int)+2 := by omega
  rw [←hn',←he'] at hsum
  change 2*Q=e*(e+1)+2*(n-e-1)*e-2 at hsum
  have hid := loss_identity_scaled n e t 1
  have hsum' : e*(e+1)+2*(n-e-1)*e-2*1=2*Q := by omega
  rw [hsum',hsl] at hid
  have hcor := witness_e_rounding N hn
  have hcen : 2*(witnessCenter N : Int)=n := by unfold witnessCenter; simp only [hp,if_true]; omega
  rw [hcen] at hcor
  have hbound := bound8_formula N
  have hp' : n%2=0 := by omega
  simp only [hp,if_true] at hbound
  change bound8 N=8*(n-1)+8+squareCorrection n at hbound
  change (n-2)*(n-2)+8*(n-1)*t-8*Q=bound8 N
  change (2*e-n)*(2*e-n)=squareCorrection n at hcor
  omega

theorem odd_witness_loss (N : Nat) (hn : 42≤N) (hp : N%2=1)
    (hN : N=L+3+2*r) (he : witnessE N=L+3) (hL : 2≤L) (hr : 0<r)
    (hc : Connected (graph L r true)) :
    ((N : Int)-2)*((N : Int)-2)+8*((N : Int)-1)*((tds L r).length : Int)-
      8*(rootSum (G:=graph L r true) (hc:=hc) (vertices L r) (root (by omega : 0<L)) : Int)=bound8 N := by
  let n : Int := N
  let e : Int := witnessE N
  let t : Int := (tds L r).length
  let Q : Int := rootSum (G:=graph L r true) (hc:=hc) (vertices L r) (root (by omega : 0<L))
  have hparam := witness_parameters N hn
  have hlmod : L%4=0 := by omega
  have ht := tds_length L r (Or.inl hlmod)
  have hsl : 2*t-e-1=2 := by omega
  have hsum := odd_layer_identity L r (by omega) hr hc
  dsimp at hsum
  have hn' : n=(L : Int)+3+2*(r : Int) := by omega
  have he' : e=(L : Int)+3 := by omega
  rw [←hn',←he'] at hsum
  change 2*Q=e*(e+1)+2*(n-e-1)*e-2*((r : Int)+2) at hsum
  have hid := loss_identity_scaled n e t ((r : Int)+2)
  rw [←hsum,hsl] at hid
  have hcor := witness_e_rounding N hn
  have hcen : 2*(witnessCenter N : Int)=n+1 := by unfold witnessCenter; simp only [show N%2≠0 by omega,if_false]; omega
  rw [hcen] at hcor
  have hbound := bound8_formula N
  have hp' : n%2≠0 := by omega
  simp only [show N%2≠0 by omega,if_false] at hbound
  change bound8 N=10*(n-1)+17+squareCorrection (n+1) at hbound
  have hD : 8*((r : Int)+2)=4*(n-e-1+5) := by omega
  have hodd := odd_square_scaled n e
  have hcor' : (2*e-n-1)*(2*e-n-1)=squareCorrection (n+1) := by
    change (2*e-(n+1))*(2*e-(n+1))=squareCorrection (n+1) at hcor
    have hh : 2*e-(n+1)=2*e-n-1 := by omega
    rw [hh] at hcor
    exact hcor
  change (n-2)*(n-2)+8*(n-1)*t-8*Q=bound8 N
  omega

#print axioms even_layer_identity
#print axioms odd_layer_identity
#print axioms even_witness_loss
#print axioms odd_witness_loss
end ThetaVertex
end TotalDomination
