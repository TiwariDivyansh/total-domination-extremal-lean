import FiniteBridge
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

theorem bound8_range (n : Nat) (hn : 42≤n) : 0≤bound8 n ∧ bound8 n<12*((n : Int)-1) := by
  have hr : n%8=0 ∨ n%8=1 ∨ n%8=2 ∨ n%8=3 ∨ n%8=4 ∨ n%8=5 ∨ n%8=6 ∨ n%8=7 := by omega
  by_cases hp : n%2=0 <;> rcases hr with h|h|h|h|h|h|h|h <;>
    simp [bound8,hp,h] <;> omega

theorem eccentric_positive (vertices : List V) (hv : vertices.Nodup) (hn : 2≤vertices.length) : 0<P.e := by
  obtain ⟨x,hx⟩ := exists_other_vertex vertices hv hn a
  have h := P.maximal x
  by_cases he : P.e=0
  · have hd : dist G hc a x=0 := by omega
    exact False.elim (hx ((dist_eq_zero_iff G hc a x).mp hd).symm)
  · omega

theorem budget_to_nat (q : Int) (hq : 0≤q) (D : Nat) (hD : 8*(D : Int)≤q) :
    D≤(q/8).toNat ∧ (((q/8).toNat : Nat) : Int)=q/8 := by
  have hnon := Int.ediv_nonneg hq (by omega : (0 : Int)≤8)
  have hh := Int.toNat_of_nonneg hnon
  exact ⟨by omega,hh⟩

/-- The exact finite threshold screen, now applied to an actual graph.
It proves slack one and excludes every nonroot leaf at the finite orders.
It does not assume the structural classification. -/
theorem finite_graph_slack_reduction (vertices : List V) (hv : vertices.Nodup)
    (hall : ∀ v : V, v∈vertices) (hn : FiniteOrder vertices.length)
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
  have hn42 : 42≤N := by rcases hn with h|h <;> omega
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
  have hepos : 1≤e := eccentric_positive P vertices hv hn2
  have hlen := path_len P vertices hv hall
  have hebound : e≤N-1 := by omega
  have hp : (e+1+d)%2=0 := by omega
  have hz : d=0 → e%4=3 := by
    intro h
    have hzero : 2*S.length=P.e+1 := by omega
    exact (zero_slack_tiling P S ht hq hs hzero (by omega)).1
  have hqB : 0≤qBudget N e d := by
    unfold qBudget
    change 0≤B-4*(d : Int)*(n-1)-(2*(e : Int)-n)*(2*(e : Int)-n)
    have hcomm : 4*(d : Int)*(n-1)=4*(n-1)*(d : Int) := by ac_rfl
    rw [hcomm]
    omega
  have hdB : 8*(D : Int)≤qBudget N e d := by
    unfold qBudget
    change 8*(D : Int)≤B-4*(d : Int)*(n-1)-(2*(e : Int)-n)*(2*(e : Int)-n)
    have hcomm : 4*(d : Int)*(n-1)=4*(n-1)*(d : Int) := by ac_rfl
    rw [hcomm]
    omega
  let dm := (qBudget N e d/8).toNat
  have hdm := budget_to_nat (qBudget N e d) hqB D hdB
  have hdmle : D≤dm := hdm.1
  have hdmcast : (dm : Int)=qBudget N e d/8 := hdm.2
  have hcert := screen_extract N e d hp hz hqB (finite_screen_pass N e d hn ⟨hepos,hebound⟩ hd)
  unfold ScreenOutput at hcert
  dsimp only at hcert
  obtain ⟨he7,hout⟩ := hcert
  have hk : k=n-(e : Int)-1 := by omega
  have hnear : ∀ x, delta P x≤2 := small_slack_delta P S ht hq hs (by omega)
  have havb : (A.map (scaledRootDiff (G:=G) (hc:=hc) (a:=a) vertices)).sum≤(A.length : Int)*B := by
    unfold scaledRootDiff
    rw [sum_map_int_mul]
    exact hav.2
  -- The rest is the direct switch on the certificate's numerical cases.
  by_cases hd2 : d=2
  · simp only [hd2,if_true] at hout
    obtain ⟨halt,hnum⟩ := hout
    have hdmcast2 : (dm : Int)=qBudget N e 2/8 := by simpa only [hd2] using hdmcast
    rw [← hdmcast2] at halt hnum
    have hlcast : (max 1 ((e : Int)-(dm : Int)))=((max 1 (e-dm) : Nat) : Int) := by omega
    change 2*B<8*(minprod n (max 1 ((e : Int)-(dm : Int))) (e : Int)-2*(dm : Int)-4*n-4*(n-(e : Int)-1)) at hnum
    rw [hlcast,← hk] at hnum
    have hnl := nonroot_leaf_screen P vertices hv hall hn2 ha B hB.1 havb dm hdmle hnear hnum
    refine ⟨by omega,he7,hnl,?_⟩
    by_cases hpar : N%2=0
    · try simp only [hpar,if_true] at halt
      change (dm : Int)≤3 ∧ (dm : Int)<n-(e : Int)-1-1 ∧ 2*(dm : Int)<n-(e : Int)-1 ∧ 2*(dm : Int)<n-(e : Int)-1+5 at halt
      rw [← hk] at halt
      simp only [show vertices.length%2=0 from hpar,if_true]
      omega
    · try simp only [hpar,if_false] at halt
      change (dm : Int)<n-(e : Int)-1-1 at halt
      rw [← hk] at halt
      simp only [show ¬ vertices.length%2=0 from hpar,if_false]
      omega
  · simp only [hd2,if_false] at hout
    obtain ⟨H,hH,hcert⟩ := hout
    have hH' := List.mem_range.mp hH
    have hcut : H+1≤e-1 := by omega
    let cut := H+1
    have hden : (e-cut+1 : Nat) = e-cut+1 := rfl
    have hcast : ((e-cut+1 : Nat) : Int)=(e : Int)-(cut : Int)+1 := by omega
    have hdivcast : ((dm/(e-cut+1) : Nat) : Int)=(dm : Int)/((e : Int)-(cut : Int)+1) := by
      rw [Int.ofNat_ediv,hcast]
    have hcutcast : (cut : Int)=(H : Int)+1 := by omega
    rw [← hdmcast] at hcert
    have hk' : ((N : Int)-(e : Int)-1)=k := hk.symm
    have hD' : deficiency P vertices≤dm := hdmle
    by_cases hd0 : d=0
    · have hzero : 2*S.length=P.e+1 := by omega
      have hleaf := zero_slack_terminal_leaf P S ht hq hs hzero (by omega)
      have hdelta := zero_slack_delta P S ht hq hs hzero
      simp only [hd0,if_true] at hcert
      obtain ⟨hh,hf⟩ := hcert
      change B<8*(minprod n ((H : Int)+1) (e : Int)-2*(dm : Int)-2*n-2*(n-(e : Int)-1)) at hh
      change ((dm : Int)/((e : Int)-((H : Int)+1)+1)+2)*B<
        8*((e : Int)*(n-1-(e : Int))-2*(dm : Int)-2*(n-(e : Int)-1)) at hf
      rw [← hcutcast,←hk] at hh hf
      rw [←hdivcast] at hf
      have hfeq : minprod n (e : Int) (e : Int)=(e : Int)*(n-1-(e : Int)) := by simp [minprod]
      rw [←hfeq] at hf
      have hzeroD := delta_path_zero P P.e (by omega)
      exact False.elim (forced_leaf_screen_impossible P vertices hv hall hn2 hmax B hB.1 havb dm 1 0 cut (e : Int)
        hD' (by omega) hdelta (P.p P.e) hleaf (by rw [P.level P.e (by omega)]; omega)
        (by rw [P.level P.e (by omega)]; omega) (by omega)
        (by simpa [minprod,e,n,N,k,cut] using hh) (by simpa [minprod,e,n,N,k,cut] using hf))
    · have hd1 : d=1 := by omega
      have hhalf : 2*S.length=P.e+2 := by omega
      obtain ⟨z,hzl,hzlev,i,hi,hzi⟩ := half_slack_forced_leaf P S ht hq hs hhalf he7
      have hzdelta := delta_min P z i hi
      simp only [hd0,if_false] at hcert
      obtain ⟨hh,hf⟩ := hcert
      change B<8*(minprod n ((H : Int)+1) (e : Int)-2*(dm : Int)-4*n-4*(n-(e : Int)-1)) at hh
      change ((dm : Int)/((e : Int)-((H : Int)+1)+1)+2)*B<
        8*(minprod n ((e : Int)-1) (e : Int)-2*(dm : Int)-2*n-4*(n-(e : Int)-1)) at hf
      rw [←hcutcast,←hk] at hh hf
      rw [←hdivcast] at hf
      exact False.elim (forced_leaf_screen_impossible P vertices hv hall hn2 hmax B hB.1 havb dm 2 1 cut ((e : Int)-1)
        hD' (by omega) hnear z hzl (by omega) (by omega) (by omega)
        (by
          change B<8*(minprod n (cut : Int) (e : Int)-2*(dm : Int)-2*n*2-2*2*k)
          have heq : 2*n*2=4*n := by omega
          rw [heq]
          exact hh) (by simpa [minprod,e,n,N,k,cut] using hf))

#print axioms bound8_range
#print axioms eccentric_positive
#print axioms budget_to_nat
#print axioms finite_graph_slack_reduction
end TotalDomination
