import ScreenTheorems
import FiniteThreshold
namespace TotalDomination

def FiniteOrder (n : Nat) : Prop := (42≤n ∧ n≤56 ∧ n%2=0) ∨ (58≤n ∧ n≤77)

theorem finite_order_pass (n : Nat) (hn : FiniteOrder n) : orderPass n=true := by
  rcases hn with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩
  · have hi : (n-42)/2<8 := by omega
    have h := List.all_eq_true.mp finite_even_42_to_56 ((n-42)/2) (List.mem_range.mpr hi)
    have he : 42+2*((n-42)/2)=n := by omega
    simpa only [he] using h
  · have hi : n-58<20 := by omega
    have h := List.all_eq_true.mp finite_threshold_58_to_77 (n-58) (List.mem_range.mpr hi)
    have he : 58+(n-58)=n := by omega
    simpa only [he] using h

theorem finite_screen_pass (n e d : Nat) (hn : FiniteOrder n)
    (he : 1≤e ∧ e≤n-1) (hd : d≤2) : screen n e d=true := by
  have hpass := finite_order_pass n hn
  unfold orderPass at hpass
  have hh := List.all_eq_true.mp hpass (e-1) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp hh d (List.mem_range.mpr (by omega))
  have heq : e-1+1=e := by omega
  simpa only [heq] using h

def qBudget (n e d : Nat) : Int :=
    bound8 n - 4*(d : Int)*((n : Int)-1) - (2*(e : Int)-(n : Int))*(2*(e : Int)-(n : Int))

/-- The certificate's post-budget branch, separated out as propositions.
It has exactly the same conservative bounds as screen. -/
def ScreenOutput (N E S : Nat) : Prop :=
  let n : Int := N
  let e : Int := E
  let k := n-e-1
  let B := bound8 N
  let D := qBudget N E S / 8
  7≤E ∧
  (if S=2 then
    (if N%2=0 then D≤3 ∧ D<k-1 ∧ 2*D<k ∧ 2*D<k+5 else D<k-1) ∧
    8*(minprod n (max 1 (e-D)) e -2*D-4*n-4*k)>2*B
   else
    ∃ H ∈ List.range (E-1),
    let h : Int := H+1
    let f := if S=0 then e*(n-1-e)-2*D-2*k else minprod n (e-1) e-2*D-2*n-4*k
    let c : Int := if S=0 then 2 else 4
    let high := minprod n h e-2*D-c*n-c*k
    let near := D/(e-h+1)
    8*high>B ∧ 8*f>(near+2)*B)

theorem screen_extract (n e d : Nat)
    (hp : (e+1+d)%2=0) (ht : d=0 → e%4=3)
    (hq : 0≤qBudget n e d) (hs : screen n e d=true) :
    ScreenOutput n e d := by
  have hz : ¬ (bound8 n - 4*(d : Int)*((n : Int)-1) - (2*(e : Int)-(n : Int))*(2*(e : Int)-(n : Int)))<0 := by
    change ¬ qBudget n e d < 0
    omega
  have hskip : ¬ (d=0 ∧ e%4≠3) := by
    intro h; exact h.2 (ht h.1)
  unfold screen at hs
  simp only [hp,Id.run] at hs
  simp [hp,hskip,hz] at hs
  unfold ScreenOutput
  by_cases he : e<7
  · simp [he] at hs
  · simp [he] at hs
    refine ⟨by omega,?_⟩
    by_cases hd : d=2
    · subst d
      by_cases hn : n%2=0
      · simp [hn,qBudget] at hs ⊢
        split at hs
        · simp at hs
        · rename_i hh
          simp at hs
          exact ⟨by omega,hs⟩
      · simp [hn,qBudget] at hs ⊢
        split at hs
        · simp at hs
        · rename_i hh
          simp at hs
          exact ⟨by omega,hs⟩
    · simp [hd,qBudget] at hs
      simp [hd,qBudget]
      exact hs

#print axioms finite_order_pass
#print axioms finite_screen_pass
#print axioms screen_extract
end TotalDomination
