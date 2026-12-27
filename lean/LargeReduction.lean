import LargeScreen
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

/-- Large-order graph-level slack reduction and exclusion of nonroot leaves. -/
theorem large_graph_slack_reduction (vertices : List V) (hv : vertices.Nodup)
    (hall : ∀ v : V, v∈vertices) (hn : 78≤vertices.length)
    (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (ha : a∈minimumDegreeVertices G vertices)
    (hmax : ∀ x∈minimumDegreeVertices G vertices, rootSum (G:=G) (hc:=hc) vertices x≤rootSum (G:=G) (hc:=hc) vertices a)
    (hbound : let A := minimumDegreeVertices G vertices
      (A.length : Int)*(((vertices.length : Int)-2)*((vertices.length : Int)-2)
        +8*((vertices.length : Int)-1)*(S.length : Int))-
        8*((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int) ≤ (A.length : Int)*bound8 vertices.length) :
    2*S.length=P.e+3 ∧ 7≤P.e ∧ (∀ x, x≠a → ¬IsLeaf G x) ∧
    (if vertices.length%2=0 then deficiency P vertices≤3 ∧
      (deficiency P vertices : Int)<((extras P vertices).length : Int)-1 ∧
      2*deficiency P vertices<(extras P vertices).length
     else (deficiency P vertices : Int)<((extras P vertices).length : Int)-1) := by
  let N := vertices.length
  let A := minimumDegreeVertices G vertices
  let e := P.e
  let k : Int := (extras P vertices).length
  let n : Int := N
  let B := bound8 N
  let D := deficiency P vertices
  let d := 2*S.length-e-1
  have hN : 78≤N := hn
  have hn42 : 42≤N := by omega
  have hn2 : 2≤vertices.length := by omega
  have hB := bound8_range N hn42
  have hA : A≠[] := minimum_degree_vertices_nonempty G vertices hall hn2
  have hav := average_loss_decomposed (G:=G) (hc:=hc) (a:=a) vertices hv hall S A hn2 hA ht hq hs hmax B hbound
  dsimp at hav
  have hroot := root_exact_loss P vertices hv hall S
  dsimp at hroot
  have hcov := true_geodesic_domination_lower_bound G hc a P.p P.e S ht hq P.level P.edge hs
  have heq : 2*S.length=e+1+d := by omega
  have hdi : (d : Int)=2*(S.length : Int)-(e : Int)-1 := by omega
  have hrootB := hav.1
  change (n-2)*(n-2)+8*(n-1)*(S.length : Int)-8*(rootSum (G:=G) (hc:=hc) vertices a : Int)≤B at hrootB
  change (n-2)*(n-2)+8*(n-1)*(S.length : Int)-8*(rootSum (G:=G) (hc:=hc) vertices a : Int)=
    (2*(e : Int)-n)*(2*(e : Int)-n)+4*(n-1)*(2*(S.length : Int)-(e : Int)-1)+8*(D : Int) at hroot
  rw [← hdi] at hroot
  have hrootbound : (2*(e : Int)-n)*(2*(e : Int)-n)+4*(n-1)*(d : Int)+8*(D : Int)≤B := by omega
  have hsq : 0≤(2*(e : Int)-n)*(2*(e : Int)-n) := by
    by_cases h : 0≤2*(e : Int)-n
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hd : d≤2 := by
    by_cases h : d≤2
    · exact h
    · have hmul := Int.mul_le_mul_of_nonneg_left (show (3 : Int)≤(d : Int) by omega) (show 0≤4*(n-1) by omega)
      change 4*(n-1)*3≤4*(n-1)*(d : Int) at hmul
      have hB' := hB.2
      change B<12*(n-1) at hB'
      omega
  have hB0 : B≤10*(n-1)+40 := (bound8_large_budget N).1
  have hk : k=n-(e : Int)-1 := by have hlen := path_len P vertices hv hall; omega
  have hnear : ∀ x, delta P x≤2 := small_slack_delta P S ht hq hs (by omega)
  have havb : (A.map (scaledRootDiff (G:=G) (hc:=hc) (a:=a) vertices)).sum≤(A.length : Int)*B := by
    unfold scaledRootDiff
    rw [sum_map_int_mul]
    exact hav.2
  by_cases hd2 : d=2
  · rw [hd2] at hrootbound
    have hbudget : (2*(e : Int)-n)*(2*(e : Int)-n)+8*(D : Int)≤2*(n-1)+40 := by omega
    have hroot' : (2*(e : Int)-n)*(2*(e : Int)-n)+8*(D : Int)+8*(n-1)≤B := by omega
    obtain ⟨he7,hnum,halt⟩ := large_one_screen N e D hN hbudget hroot'
    have hnl := nonroot_leaf_screen P vertices hv hall hn2 ha B hB.1 havb D (Nat.le_refl _) hnear
      (by simpa [minprod,N,e,D,B,k,n,show ((extras P vertices).length : Int)=((vertices.length : Int)-(P.e : Int)-1) from hk] using hnum)
    refine ⟨by omega,he7,hnl,?_⟩
    by_cases hp : N%2=0
    · simp only [hp,if_true] at halt
      simp only [show vertices.length%2=0 from hp,if_true]
      rw [←hk] at halt
      omega
    · simp only [hp,if_false] at halt
      simp only [show ¬ vertices.length%2=0 from hp,if_false]
      rw [←hk] at halt
      exact halt
  · by_cases hd0 : d=0
    · rw [hd0] at hrootbound
      have hbudget : (2*(e : Int)-n)*(2*(e : Int)-n)+8*(D : Int)≤10*(n-1)+40 := by omega
      obtain ⟨he7,hcut,hhigh,hforced⟩ := large_zero_screen N e D hN hbudget
      let cut := (N+7)/8
      have hzero : 2*S.length=P.e+1 := by omega
      have hleaf := zero_slack_terminal_leaf P S ht hq hs hzero (by omega)
      have hdelta := zero_slack_delta P S ht hq hs hzero
      have hzdelta := delta_path_zero P P.e (by omega)
      exact False.elim (forced_leaf_screen_impossible P vertices hv hall hn2 hmax B hB.1 havb D 1 0 cut (e : Int)
        (Nat.le_refl _) hcut hdelta (P.p P.e) hleaf (by rw [P.level P.e (by omega)]; exact hcut)
        (by rw [P.level P.e (by omega)]; omega) (by omega)
        (by simpa [minprod,N,e,D,B,k,n,cut,show ((extras P vertices).length : Int)=((vertices.length : Int)-(P.e : Int)-1) from hk] using hhigh)
        (by simpa [minprod,N,e,D,B,k,n,cut,show ((extras P vertices).length : Int)=((vertices.length : Int)-(P.e : Int)-1) from hk] using hforced))
    · have hd1 : d=1 := by omega
      rw [hd1] at hrootbound
      have hbudget : (2*(e : Int)-n)*(2*(e : Int)-n)+8*(D : Int)≤6*(n-1)+40 := by omega
      obtain ⟨he7,hcut,hhigh,hforced⟩ := large_half_screen N e D hN hbudget
      let cut := (N+5)/6
      have hhalf : 2*S.length=P.e+2 := by omega
      obtain ⟨z,hzl,hzlev,i,hi,hzi⟩ := half_slack_forced_leaf P S ht hq hs hhalf he7
      have hzdelta := delta_min P z i hi
      exact False.elim (forced_leaf_screen_impossible P vertices hv hall hn2 hmax B hB.1 havb D 2 1 cut ((e : Int)-1)
        (Nat.le_refl _) (by omega) hnear z hzl (by omega) (by omega) (by omega)
        (by
          change B<8*(minprod n (cut : Int) (e : Int)-2*(D : Int)-2*n*2-2*2*k)
          have heq : 2*n*2=4*n := by omega
          rw [heq]
          simpa [minprod,N,e,D,B,k,n,cut,show ((extras P vertices).length : Int)=((vertices.length : Int)-(P.e : Int)-1) from hk] using hhigh)
        (by simpa [minprod,N,e,D,B,k,n,cut,show ((extras P vertices).length : Int)=((vertices.length : Int)-(P.e : Int)-1) from hk] using hforced))

#print axioms large_graph_slack_reduction
end TotalDomination
