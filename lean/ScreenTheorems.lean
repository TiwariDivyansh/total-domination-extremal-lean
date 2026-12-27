import ScreenBridge
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

noncomputable def scaledRootDiff (vertices : List V) (x : V) : Int :=
    8*((rootSum (G:=G) (hc:=hc) vertices a : Int)-(rootSum (G:=G) (hc:=hc) vertices x : Int))

/-- Conservative projection loss for an actual vertex in a level interval. -/
theorem projection_interval (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (x : V) (dm c cx : Nat) (l r : Int)
    (hd : deficiency P vertices≤dm) (hdelta : ∀ v, delta P v≤c) (hxdelta : delta P x≤cx)
    (hl : l≤(dist G hc a x : Int)) (hr : (dist G hc a x : Int)≤r) :
    let n : Int := vertices.length
    let k : Int := (extras P vertices).length
    8*(min (l*(n-1-l)) (r*(n-1-r))-2*(dm : Int)-2*n*(cx : Int)-2*(c : Int)*k) ≤
      scaledRootDiff (G:=G) (hc:=hc) (a:=a) vertices x := by
  dsimp
  let n : Int := vertices.length
  let k : Int := (extras P vertices).length
  let i : Int := dist G hc a x
  have hbase := true_summed_projection P vertices hv hall x
  dsimp at hbase
  have hmin := concave_min n l i r hl hr
  have hsum := delta_sum_bound P vertices hv hall c hdelta
  have hsum' : ((vertices.map (delta P)).sum : Int)≤(c : Int)*k := by
    have h' := Int.ofNat_le.mpr hsum
    simpa only [Int.ofNat_mul] using h'
  have hsum2 : 2*((vertices.map (delta P)).sum : Int) ≤ 2*(c : Int)*k := by
    have hh := Int.mul_le_mul_of_nonneg_left hsum' (show 0≤(2 : Int) by omega)
    simpa only [Int.mul_assoc] using hh
  have hcx : (delta P x : Int)≤(cx : Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hcx (show 0≤2*n by omega)
  change (rootSum (G:=G) (hc:=hc) vertices a : Int)-(rootSum (G:=G) (hc:=hc) vertices x : Int)≥
    i*(n-1-i)-2*(deficiency P vertices : Int)-2*n*(delta P x : Int)-2*((vertices.map (delta P)).sum : Int) at hbase
  unfold scaledRootDiff
  change 8*(min (l*(n-1-l)) (r*(n-1-r))-2*(dm : Int)-2*n*(cx : Int)-2*(c : Int)*k) ≤ _
  omega

theorem A_nodup (vertices : List V) (hv : vertices.Nodup) :
    (minimumDegreeVertices G vertices).Nodup := by
  unfold minimumDegreeVertices
  exact List.Sublist.nodup List.filter_sublist hv

/-- General graph-level forced-leaf screening implication. The inequalities
are numerical inputs (e.g. from a finite certificate), not hidden graph
assumptions. The source list is the actual minimum-degree set. -/
theorem forced_leaf_screen_impossible (vertices : List V) (hv : vertices.Nodup)
    (hall : ∀ v : V, v∈vertices) (hn : 2≤vertices.length)
    (hmax : ∀ x∈minimumDegreeVertices G vertices,
      rootSum (G:=G) (hc:=hc) vertices x≤rootSum (G:=G) (hc:=hc) vertices a)
    (B : Int) (hB : 0≤B)
    (hbound : ((minimumDegreeVertices G vertices).map (scaledRootDiff (G:=G) (hc:=hc) (a:=a) vertices)).sum
      ≤ ((minimumDegreeVertices G vertices).length : Int)*B)
    (dm c cx h : Nat) (l : Int)
    (hd : deficiency P vertices≤dm) (hh : h≤P.e)
    (hdelta : ∀ v, delta P v≤c)
    (z : V) (hz : IsLeaf G z) (hzlevel : h≤dist G hc a z) (hzlow : l≤(dist G hc a z : Int))
    (hzdelta : delta P z≤cx)
    (hhigh : let n : Int := vertices.length; let k : Int := (extras P vertices).length
      B < 8*(min ((h : Int)*(n-1-(h : Int))) ((P.e : Int)*(n-1-(P.e : Int)))
       -2*(dm : Int)-2*n*(c : Int)-2*(c : Int)*k))
    (hforced : let n : Int := vertices.length; let k : Int := (extras P vertices).length
      ((dm/(P.e-h+1) : Nat)+2 : Int)*B <
        8*(min (l*(n-1-l)) ((P.e : Int)*(n-1-(P.e : Int)))
       -2*(dm : Int)-2*n*(cx : Int)-2*(c : Int)*k)) : False := by
  classical
  let A := minimumDegreeVertices G vertices
  let near := fun x : V => decide (dist G hc a x < h)
  let f := scaledRootDiff (G:=G) (hc:=hc) (a:=a) vertices
  have hAn := A_nodup (G:=G) vertices hv
  have hza : z∈A := (min_degree_iff_leaf hc vertices hv hall hn ⟨z,hz⟩ z).mpr hz
  have hzn : near z=false := by simp [near,Nat.not_lt.mpr hzlevel]
  have hcnt := near_leaf_count P vertices hv hall hn h hh ⟨z,hz⟩
  have hdiv : deficiency P vertices/(P.e-h+1)≤dm/(P.e-h+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact Nat.le_trans (Nat.div_mul_le_self _ _) hd
  have hq : A.countP near≤dm/(P.e-h+1)+1 := by
    change A.countP near≤deficiency P vertices/(P.e-h+1)+1 at hcnt
    omega
  have hzero : ∀ x∈A, 0≤f x := by
    intro x hx
    have hh' := hmax x hx
    unfold f scaledRootDiff
    omega
  have hfar : ∀ x∈A, near x=false → B≤f x := by
    intro x hx hnear
    have hl : h≤dist G hc a x := by simpa [near] using hnear
    have hproj := projection_interval P vertices hv hall x dm c c (h : Int) (P.e : Int)
      hd hdelta (hdelta x) (by omega) (by have hh' := P.maximal x; omega)
    dsimp at hproj hhigh
    change _≤f x at hproj
    omega
  have hfor := projection_interval P vertices hv hall z dm c cx l (P.e : Int)
    hd hdelta hzdelta hzlow (by have hh' := P.maximal z; omega)
  dsimp at hfor hforced
  change _≤f z at hfor
  have hf : ((dm/(P.e-h+1)+1 : Nat) + 1 : Int)*B<f z := by
    -- Both expressions have the same coefficient after coercion.
    have heq : ((dm/(P.e-h+1)+1 : Nat) + 1 : Int) = ((dm/(P.e-h+1) : Nat)+2 : Int) := by omega
    rw [heq]
    omega
  have hcontra := forced_average_contradiction A hAn near z hza hzn B hB _ hq f hzero hfar hf
  change (A.map f).sum≤(A.length : Int)*B at hbound
  omega

theorem nonroot_leaf_level (vertices : List V) (x : V) (hl : IsLeaf G x) (hne : x≠a)
    (hall : ∀ v : V, v∈vertices) (dm : Nat) (hd : deficiency P vertices≤dm) :
    (max 1 (P.e-dm) : Nat)≤dist G hc a x := by
  classical
  have hpos : 1≤dist G hc a x := by
    by_cases h : dist G hc a x=0
    · exact False.elim (hne ((dist_eq_zero_iff G hc a x).mp h).symm)
    · omega
  by_cases hp : OnPath P x
  · rcases leaf_on_path_endpoint P x hl hp with h | h
    · exact False.elim (hne h)
    · rw [h,P.level P.e (by omega)]
      have he : 1≤P.e := by rw [h,P.level P.e (by omega)] at hpos; exact hpos
      omega
  · have hx : x∈extras P vertices := by
      unfold extras
      apply List.mem_filter.mpr
      refine ⟨hall x,decide_eq_true ?_⟩
      intro h
      obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact hp ⟨i,by have hh := List.mem_range.mp hi; omega,he.symm⟩
    have hD := sum_mem_le (extras P vertices) (fun y => P.e-dist G hc a y) x hx
    change P.e-dist G hc a x≤deficiency P vertices at hD
    omega

/-- A nonroot leaf is impossible under the slack-one numerical screen. -/
theorem nonroot_leaf_screen (vertices : List V) (hv : vertices.Nodup)
    (hall : ∀ v : V, v∈vertices) (hn : 2≤vertices.length)
    (ha : a∈minimumDegreeVertices G vertices)
    (B : Int) (hB : 0≤B)
    (hbound : ((minimumDegreeVertices G vertices).map (scaledRootDiff (G:=G) (hc:=hc) (a:=a) vertices)).sum
      ≤ ((minimumDegreeVertices G vertices).length : Int)*B)
    (dm : Nat) (hd : deficiency P vertices≤dm)
    (hdelta : ∀ v, delta P v≤2)
    (hnum : let n : Int := vertices.length; let k : Int := (extras P vertices).length
      let l : Int := ((max 1 (P.e-dm) : Nat) : Int)
      2*B < 8*(min (l*(n-1-l)) ((P.e : Int)*(n-1-(P.e : Int)))-2*(dm : Int)-4*n-4*k)) :
    ∀ x, x≠a → ¬ IsLeaf G x := by
  intro x hne hx
  let A := minimumDegreeVertices G vertices
  let f := scaledRootDiff (G:=G) (hc:=hc) (a:=a) vertices
  have hxA : x∈A := (min_degree_iff_leaf hc vertices hv hall hn ⟨x,hx⟩ x).mpr hx
  have hfar : ∀ y∈A, y≠a → 2*B<f y := by
    intro y hy hyne
    have hyl := (min_degree_iff_leaf hc vertices hv hall hn ⟨x,hx⟩ y).mp hy
    have hlevel := nonroot_leaf_level P vertices y hyl hyne hall dm hd
    have hproj := projection_interval P vertices hv hall y dm 2 2 ((max 1 (P.e-dm) : Nat) : Int) (P.e : Int)
      hd hdelta (hdelta y) (by omega) (by have hh := P.maximal y; omega)
    let n : Int := vertices.length
    let k : Int := (extras P vertices).length
    let l : Int := (max 1 (P.e-dm) : Nat)
    change 8*(min (l*(n-1-l)) ((P.e : Int)*(n-1-(P.e : Int)))-2*(dm : Int)-2*n*2-2*2*k)≤f y at hproj
    change 2*B<8*(min (l*(n-1-l)) ((P.e : Int)*(n-1-(P.e : Int)))-2*(dm : Int)-4*n-4*k) at hnum
    have heq : 2*n*2=4*n := by omega
    rw [heq] at hproj
    omega
  have hzero : 0≤f a := by simp [f,scaledRootDiff]
  have hcontra := nonroot_average_contradiction A (A_nodup (G:=G) vertices hv) a x ha hxA hne B hB f hzero hfar
  change (A.map f).sum≤(A.length : Int)*B at hbound
  omega

#print axioms projection_interval
#print axioms A_nodup
#print axioms forced_leaf_screen_impossible
#print axioms nonroot_leaf_level
#print axioms nonroot_leaf_screen
end TotalDomination
