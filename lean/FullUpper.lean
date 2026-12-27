import LargeReduction
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G}

/-- Universal sharp upper bound for all large orders. -/
theorem large_sharp_average (vertices : List V) (hv : vertices.Nodup)
    (hall : ∀ v : V, v∈vertices) (hn : 78≤vertices.length)
    (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S) :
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
    have hn2 : 2≤N := by omega
    obtain ⟨a,ha,hmax⟩ := rootSum_max_min_degree (G:=G) (hc:=hc) vertices hv hall hn2
    obtain ⟨e,p,_,hmaxGeo,hlevel,hedge⟩ := eccentric_geodesic_exists G hc a vertices hall
    let P : EccGeo G hc a := ⟨e,p,hlevel,hedge,hmaxGeo⟩
    obtain ⟨hsl,he7,hleaf,hnum⟩ := large_graph_slack_reduction P vertices hv hall hn S ht hq hs ha hmax hlow
    have hcl := classification_full P vertices hv hall S ht hq hs hsl he7 hleaf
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

def SharpOrder (n : Nat) : Prop := (42≤n ∧ n%2=0) ∨ (59≤n ∧ n%2=1)

/-- Exact proposed upper bound for every order in the claimed range,
with no structural or numerical hypothesis beyond the graph assumptions. -/
theorem sharp_average_upper (vertices : List V) (hv : vertices.Nodup)
    (hall : ∀ v : V, v∈vertices) (hn : SharpOrder vertices.length)
    (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S) :
    let A := minimumDegreeVertices G vertices
    (A.length : Int)*(((vertices.length : Int)-2)*((vertices.length : Int)-2)+8*((vertices.length : Int)-1)*(S.length : Int))-
    8*((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int) ≥ (A.length : Int)*bound8 vertices.length := by
  by_cases hl : 78≤vertices.length
  · exact large_sharp_average vertices hv hall hl S ht hq hs
  · have hf : FiniteOrder vertices.length := by unfold FiniteOrder; rcases hn with h|h <;> omega
    exact finite_sharp_average vertices hv hall hf S ht hq hs

theorem sharp_total_domination_upper (vertices : List V) (hv : vertices.Nodup)
    (hall : ∀ v : V, v∈vertices) (hn : SharpOrder vertices.length)
    (hn2 : 2≤vertices.length) (ht : TriangleFree G) (hq : FourCycleFree G) :
    let A := minimumDegreeVertices G vertices
    let t := totalDominationNumber G hc vertices hv hall hn2
    (A.length : Int)*(((vertices.length : Int)-2)*((vertices.length : Int)-2)+8*((vertices.length : Int)-1)*(t : Int))-
    8*((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int) ≥ (A.length : Int)*bound8 vertices.length := by
  obtain ⟨S,hS,he⟩ := totalDominationNumber_spec G hc vertices hv hall hn2
  dsimp
  rw [←he]
  exact sharp_average_upper vertices hv hall hn S ht hq hS.2.1

#print axioms large_sharp_average
#print axioms sharp_average_upper
#print axioms sharp_total_domination_upper
end TotalDomination
