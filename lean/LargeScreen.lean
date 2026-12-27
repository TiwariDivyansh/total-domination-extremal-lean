import LargeArithmetic
namespace TotalDomination

theorem large_zero_screen (N E D : Nat) (hn : 78≤N)
    (h : (2*(E : Int)-(N : Int))*(2*(E : Int)-(N : Int))+8*(D : Int)≤10*((N : Int)-1)+40) :
    let H := (N+7)/8
    let n : Int := N
    let e : Int := E
    let k : Int := n-e-1
    let B := bound8 N
    7≤E ∧ H≤E ∧
    B < 8*(minprod n (H : Int) e - 2*(D : Int)-2*n-2*k) ∧
    ((D/(E-H+1) : Nat)+2 : Int)*B < 8*(minprod n e e-2*(D : Int)-2*k) := by
  dsimp
  let n : Int := N
  let e : Int := E
  let d : Int := D
  let H := (N+7)/8
  let l : Int := H
  let k := n-e-1
  let B := bound8 N
  let B0 := 10*(n-1)+40
  change 7≤E ∧ H≤E ∧ B<8*(minprod n l e-2*d-2*n-2*k) ∧
    ((D/(E-H+1) : Nat)+2 : Int)*B<8*(minprod n e e-2*d-2*k)
  have hn' : 78≤n := by omega
  have h0 : 0≤d := by omega
  have hB : B≤B0 := (bound8_large_budget N).1
  have hB0 : 0≤B0 := by omega
  have hs := int_sq_nonneg (2*e-n)
  change (2*e-n)*(2*e-n)+8*d≤B0 at h
  have hr := large_e_range_zero n e d hn' h0 h
  have hl1 : n≤8*l := by dsimp [l,H,n]; omega
  have hl2 : 8*l≤n+7 := by dsimp [l,H,n]; omega
  have hle : H≤E := by omega
  have hnear : D/(E-H+1)≤7 := by
    have hden : ((E-H+1 : Nat) : Int)=e-l+1 := by omega
    have hD : D<(E-H+1)*8 := by omega
    have hh := (Nat.div_lt_iff_lt_mul (by omega : 0<E-H+1)).mpr (by simpa only [Nat.mul_comm] using hD)
    omega
  have hprod1 := large_zero_high_prod n l hn' hl1 (by omega)
  have hprod2 := large_zero_high_prod n e hn' (by omega) hr.2
  have ht := zero_high_leaf n hn'
  have hhigh : B<8*(minprod n l e-2*d-2*n-2*k) := by
    unfold minprod
    rw [Int.min_def]
    split <;> omega
  have hf := large_zero_forced_prod n e hn' hr.1 hr.2
  have ht' := zero_forced_leaf n hn'
  have hmul := Int.mul_le_mul_of_nonneg_left hB (show 0≤((D/(E-H+1) : Nat)+2 : Int) by exact Int.add_nonneg (Int.ofNat_nonneg _) (by decide))
  have hmul' := Int.mul_le_mul_of_nonneg_right (show ((D/(E-H+1) : Nat)+2 : Int)≤9 by omega) hB0
  change ((D/(E-H+1) : Nat)+2 : Int)*B0≤9*B0 at hmul'
  have hforced : ((D/(E-H+1) : Nat)+2 : Int)*B < 8*(minprod n e e-2*d-2*k) := by
    simp [minprod]
    omega
  exact ⟨by omega,hle,hhigh,hforced⟩

theorem large_half_screen (N E D : Nat) (hn : 78≤N)
    (h : (2*(E : Int)-(N : Int))*(2*(E : Int)-(N : Int))+8*(D : Int)≤6*((N : Int)-1)+40) :
    let H := (N+5)/6
    let n : Int := N
    let e : Int := E
    let k : Int := n-e-1
    let B := bound8 N
    7≤E ∧ H≤E-1 ∧
    B < 8*(minprod n (H : Int) e-2*(D : Int)-4*n-4*k) ∧
    ((D/(E-H+1) : Nat)+2 : Int)*B < 8*(minprod n (e-1) e-2*(D : Int)-2*n-4*k) := by
  dsimp
  let n : Int := N
  let e : Int := E
  let d : Int := D
  let H := (N+5)/6
  let l : Int := H
  let k := n-e-1
  let B := bound8 N
  let B0 := 10*(n-1)+40
  change 7≤E ∧ H≤E-1 ∧ B<8*(minprod n l e-2*d-4*n-4*k) ∧
    ((D/(E-H+1) : Nat)+2 : Int)*B<8*(minprod n (e-1) e-2*d-2*n-4*k)
  have hn' : 78≤n := by omega
  have h0 : 0≤d := by omega
  have hB : B≤B0 := (bound8_large_budget N).1
  have hB0 : 0≤B0 := by omega
  have hs := int_sq_nonneg (2*e-n)
  change (2*e-n)*(2*e-n)+8*d≤6*(n-1)+40 at h
  have hr := large_e_range_half n e d hn' h0 h
  have hl1 : n≤6*l := by dsimp [l,H,n]; omega
  have hl2 : 6*l≤n+5 := by dsimp [l,H,n]; omega
  have hle : H≤E-1 := by omega
  have hnear : D/(E-H+1)≤4 := by
    have hden : ((E-H+1 : Nat) : Int)=e-l+1 := by omega
    have hD : D<(E-H+1)*5 := by omega
    have hh := (Nat.div_lt_iff_lt_mul (by omega : 0<E-H+1)).mpr (by simpa only [Nat.mul_comm] using hD)
    omega
  have hprod1 := large_half_high_prod n l hn' hl1 (by omega)
  have hprod2 := large_half_high_prod n e hn' (by omega) hr.2
  have ht := half_high_leaf n hn'
  have hhigh : B<8*(minprod n l e-2*d-4*n-4*k) := by
    unfold minprod
    rw [Int.min_def]
    split <;> omega
  have hf1 := large_half_forced_prod n (e-1) hn' (by omega) (by omega)
  have hf2 := large_half_forced_prod n e hn' (by omega) (by omega)
  have ht' := half_forced_leaf n hn'
  have hmul := Int.mul_le_mul_of_nonneg_left hB (show 0≤((D/(E-H+1) : Nat)+2 : Int) by exact Int.add_nonneg (Int.ofNat_nonneg _) (by decide))
  have hmul' := Int.mul_le_mul_of_nonneg_right (show ((D/(E-H+1) : Nat)+2 : Int)≤6 by omega) hB0
  change ((D/(E-H+1) : Nat)+2 : Int)*B0≤6*B0 at hmul'
  have hforced : ((D/(E-H+1) : Nat)+2 : Int)*B < 8*(minprod n (e-1) e-2*d-2*n-4*k) := by
    unfold minprod
    rw [Int.min_def]
    split <;> omega
  exact ⟨by omega,hle,hhigh,hforced⟩

theorem large_one_screen (N E D : Nat) (hn : 78≤N)
    (h : (2*(E : Int)-(N : Int))*(2*(E : Int)-(N : Int))+8*(D : Int)≤2*((N : Int)-1)+40)
    (hroot : (2*(E : Int)-(N : Int))*(2*(E : Int)-(N : Int))+8*(D : Int)+8*((N : Int)-1)≤bound8 N) :
    let n : Int := N
    let e : Int := E
    let k : Int := n-e-1
    let l : Int := (max 1 (E-D) : Nat)
    7≤E ∧ 2*bound8 N<8*(minprod n l e-2*(D : Int)-4*n-4*k) ∧
    (if N%2=0 then D≤3 ∧ (D : Int)<k-1 ∧ 2*(D : Int)<k else (D : Int)<k-1) := by
  dsimp
  let n : Int := N
  let e : Int := E
  let d : Int := D
  let k := n-e-1
  let l : Int := (max 1 (E-D) : Nat)
  let B := bound8 N
  change 7≤E ∧ 2*B<8*(minprod n l e-2*d-4*n-4*k) ∧
    (if N%2=0 then D≤3 ∧ d<k-1 ∧ 2*d<k else d<k-1)
  have hn' : 78≤n := by omega
  have h0 : 0≤d := by omega
  have hB := bound8_large_budget N
  have hb : B≤10*(n-1)+40 := hB.1
  have hs := int_sq_nonneg (2*e-n)
  change (2*e-n)*(2*e-n)+8*d≤2*(n-1)+40 at h
  change (2*e-n)*(2*e-n)+8*d+8*(n-1)≤B at hroot
  have hr := large_e_range_one n e d hn' h0 h
  have hl := large_one_leaf_level n e d hn' h
  have hl' : l=e-d := by dsimp [l]; omega
  have hprod1 := large_one_high_prod n l hn' (by omega) (by omega)
  have hprod2 := large_one_high_prod n e hn' (by omega) hr.2
  have ht := one_high_leaf n hn'
  have hhigh : 2*B<8*(minprod n l e-2*d-4*n-4*k) := by
    unfold minprod
    rw [Int.min_def]
    split <;> omega
  refine ⟨by omega,hhigh,?_⟩
  by_cases hp : N%2=0
  · have hb' : B≤8*(n-1)+24 := hB.2 hp
    simp only [hp,if_true]
    omega
  · simp only [hp,if_false]
    omega

#print axioms large_zero_screen
#print axioms large_half_screen
#print axioms large_one_screen
end TotalDomination
