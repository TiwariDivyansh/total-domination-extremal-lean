import FiniteReduction
import FinalArithmetic
namespace TotalDomination
universe u

theorem bound8_formula (n : Nat) :
    bound8 n = if n%2=0 then 8*((n : Int)-1)+8+squareCorrection (n : Int)
      else 10*((n : Int)-1)+17+squareCorrection ((n : Int)+1) := by
  have hr : n%8=0 ∨ n%8=1 ∨ n%8=2 ∨ n%8=3 ∨ n%8=4 ∨ n%8=5 ∨ n%8=6 ∨ n%8=7 := by omega
  have hc : (n : Int)%8=((n%8 : Nat) : Int) := by omega
  have hc1 : ((n : Int)+1)%8=((n%8+1)%8 : Nat) := by omega
  by_cases hp : n%2=0 <;> rcases hr with h|h|h|h|h|h|h|h <;>
    simp [bound8,squareCorrection,hp,h,hc,hc1] <;> omega

/-- Finite sharp root loss from the remaining structural alternatives.
Unlike the earlier arithmetic lemma, the exclusions are supplied by the
graph-level finite reduction. -/
theorem finite_sharp_root_loss (n e k D : Int) (hke : k=n-e-1)
    (he : e%2=1) (hD : D<k-1)
    (hE : n%2=0 → 2*D<k)
    (h : DeficiencyAlternatives e k D) :
    (if n%2=0 then 8*(n-1)+8+squareCorrection n else 10*(n-1)+17+squareCorrection (n+1)) ≤
      (2*e-n)*(2*e-n)+8*(n-1)+8*D := by
  by_cases hn : n%2=0
  · have h2 := hE hn
    have hh : e%4=3 ∧ 1≤D := by
      rcases h with h|h|h|h <;> omega
    have hsq := nearest_progression_square n e hn hh.1
    simp only [hn,if_true]
    omega
  · have hk : k%2=1 := by omega
    have hn' : n%2=1 := by omega
    obtain ⟨he',hD'⟩ := odd_classification_elimination e k D hk hD h
    have hsq := nearest_progression_square (n+1) e (by omega) he'
    have ha := odd_square_scaled n e
    rw [←hke] at ha
    have heq : 2*e-(n+1)=2*e-n-1 := by omega
    rw [heq] at hsq
    simp only [hn,if_false]
    omega

variable {V : Type u} {G : Graph V} {hc : Connected G}

/-- Hypothesis encoding precisely the manuscript's still-unformalized core
deficiency classification, restricted to this graph and dominating set. -/
def StructuralAlternativesFor (S : List V) (vertices : List V) : Prop :=
  ∀ (a : V) (P : EccGeo G hc a),
    7≤P.e → 2*S.length=P.e+3 → (∀ x, x≠a → ¬ IsLeaf G x) →
    DeficiencyAlternatives (P.e : Int) ((extras P vertices).length : Int) (deficiency P vertices : Int)

/-- The sharp upper bound for the finite interval, CONDITIONAL on the
structural classification. All other parts of the finite upper-bound
argument, including graph-geometric leaf exclusions, are proved here.
The construction/attainment half is not asserted. -/
theorem finite_sharp_average_conditional (vertices : List V) (hv : vertices.Nodup)
    (hall : ∀ v : V, v∈vertices) (hn : FiniteOrder vertices.length)
    (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (hclass : StructuralAlternativesFor (G:=G) (hc:=hc) S vertices) :
    let A := minimumDegreeVertices G vertices
    (A.length : Int)*(((vertices.length : Int)-2)*((vertices.length : Int)-2)+8*((vertices.length : Int)-1)*(S.length : Int))-
    8*((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int) ≥ (A.length : Int)*bound8 vertices.length := by
  dsimp
  let N := vertices.length
  let A := minimumDegreeVertices G vertices
  let n : Int := N
  let B := bound8 N
  let m : Int := A.length
  let t : Int := S.length
  let Tot : Int := ((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int)
  let L : Int := m*((n-2)*(n-2)+8*(n-1)*t)-8*Tot
  change L≥m*B
  by_cases hb : L≥m*B
  · exact hb
  · have hlow : L≤m*B := by omega
    have hn2 : 2≤N := by rcases hn with h|h <;> omega
    obtain ⟨a,ha,hmax⟩ := rootSum_max_min_degree (G:=G) (hc:=hc) vertices hv hall hn2
    obtain ⟨e,p,_,hmaxGeo,hlevel,hedge⟩ := eccentric_geodesic_exists G hc a vertices hall
    let P : EccGeo G hc a := ⟨e,p,hlevel,hedge,hmaxGeo⟩
    obtain ⟨hsl,he7,hleaf,hnum⟩ := finite_graph_slack_reduction P vertices hv hall hn S ht hq hs ha hmax hlow
    have hcl := hclass a P he7 hsl hleaf
    let D : Int := deficiency P vertices
    let k : Int := (extras P vertices).length
    let E : Int := P.e
    let Q : Int := rootSum (G:=G) (hc:=hc) vertices a
    have hl := path_len P vertices hv hall
    have hk : k=n-E-1 := by omega
    have heodd : E%2=1 := by omega
    have hpar : n%2=0 ↔ N%2=0 := by omega
    have hD : D<k-1 := by
      by_cases h : N%2=0
      · simp only [show vertices.length%2=0 from h,if_true] at hnum
        exact hnum.2.1
      · simp only [show ¬ vertices.length%2=0 from h,if_false] at hnum
        exact hnum
    have hE : n%2=0 → 2*D<k := by
      intro h
      have hh := hpar.mp h
      simp only [show vertices.length%2=0 from hh,if_true] at hnum
      have hineq := hnum.2.2
      change 2*(deficiency P vertices : Int)<(extras P vertices).length
      omega
    have hroot := root_exact_loss P vertices hv hall S
    dsimp at hroot
    change (n-2)*(n-2)+8*(n-1)*t-8*Q=
      (2*E-n)*(2*E-n)+4*(n-1)*(2*t-E-1)+8*D at hroot
    have hsi : 2*t-E-1=2 := by omega
    rw [hsi] at hroot
    have hc8 : B=(if n%2=0 then 8*(n-1)+8+squareCorrection n else 10*(n-1)+17+squareCorrection (n+1)) := by
      have hh := bound8_formula N
      by_cases h : N%2=0
      · have hi := hpar.mpr h
        simp only [h,if_true] at hh
        simp only [hi,if_true]
        exact hh
      · have hi : ¬ n%2=0 := fun hh => h (hpar.mp hh)
        simp only [h,if_false] at hh
        simp only [hi,if_false]
        exact hh
    have hrootlower := finite_sharp_root_loss n E k D hk heodd hD hE hcl
    rw [←hc8] at hrootlower
    have hr : B≤(n-2)*(n-2)+8*(n-1)*t-8*Q := by
      have hh : 4*(n-1)*2=8*(n-1) := by omega
      rw [hh] at hroot
      omega
    have hsum := list_sum_mono_nat A (rootSum (G:=G) (hc:=hc) vertices) (fun _ => rootSum (G:=G) (hc:=hc) vertices a) hmax
    rw [list_sum_const_nat] at hsum
    have ht : Tot≤Q*m := by
      have hh := Int.ofNat_le.mpr hsum
      simpa only [Int.ofNat_mul] using hh
    have hmul := Int.mul_le_mul_of_nonneg_left hr (show 0≤m by omega)
    have hmul2 : m*((n-2)*(n-2)+8*(n-1)*t-8*Q)=m*((n-2)*(n-2)+8*(n-1)*t)-8*(Q*m) := by
      rw [Int.mul_sub]
      have hh : m*(8*Q)=8*(Q*m) := by ac_rfl
      rw [hh]
    rw [hmul2] at hmul
    unfold L
    omega

#print axioms bound8_formula
#print axioms finite_sharp_root_loss
#print axioms finite_sharp_average_conditional
end TotalDomination
