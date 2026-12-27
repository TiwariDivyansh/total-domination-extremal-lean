import LeafAveraging
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

theorem sum_if_count {A : Type u} (xs : List A) (p : A→Bool) (c : Int) :
    (xs.map (fun x => if p x then c else 0)).sum = c*(xs.countP p : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [List.countP_cons,hp,ih,Int.mul_add,Int.ofNat_add,Int.add_comm]

theorem count_complement {A : Type u} (xs : List A) (p : A→Bool) :
    xs.countP p + xs.countP (fun x => !p x)=xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [List.countP_cons,hp] <;> omega

theorem count_eq_one_of_mem {A : Type u} [DecidableEq A] (xs : List A) (hn : xs.Nodup)
    (z : A) (hz : z∈xs) : xs.countP (fun x => decide (x=z))=1 := by
  have hle := countP_unique_le_one xs (fun x => decide (x=z)) hn (by
    intro x _ y _ h1 h2
    exact (of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)
  have hpos : 0 < xs.countP (fun x => decide (x=z)) := List.countP_pos_iff.mpr ⟨z,hz,decide_eq_true rfl⟩
  omega

/-- Generic averaging obstruction: near vertices may contribute zero, but
every far vertex contributes at least B and one forced vertex pays for all
the near ones, with a strictly positive surplus. -/
theorem forced_average_contradiction {A : Type u} (xs : List A) (hn : xs.Nodup)
    (near : A→Bool) (z : A) (hz : z∈xs) (hzn : near z=false)
    (B : Int) (hB : 0≤B) (q : Nat) (hcount : xs.countP near≤q)
    (f : A→Int) (hzero : ∀ x∈xs, 0≤f x)
    (hfar : ∀ x∈xs, near x=false → B≤f x)
    (hforced : (q+1 : Int)*B<f z) :
    (xs.length : Int)*B < (xs.map f).sum := by
  classical
  let g := fun x : A => (if !near x then B else 0)+
    (if decide (x=z) then (q : Int)*B+1 else 0)
  have hmono := sum_map_int_mono xs g f (by
    intro x hx
    by_cases he : x=z
    · subst x
      simp [g,hzn]
      have h : (↑q+1)*B=(q : Int)*B+B := by rw [Int.add_mul,Int.one_mul]
      rw [h] at hforced
      omega
    · cases hp : near x
      · simp [g,hp,he]
        exact hfar x hx hp
      · simp [g,hp,he]
        exact hzero x hx)
  have hc := count_complement xs near
  have hone := count_eq_one_of_mem xs hn z hz
  have hg : (xs.map g).sum = B*(xs.countP (fun x => !near x) : Int)+(q : Int)*B+1 := by
    unfold g
    rw [sum_map_int_add,sum_if_count,sum_if_count,hone]
    simp [Int.add_assoc]
  have hcount' : (xs.countP near : Int) ≤ q := by omega
  have hprod := Int.mul_le_mul_of_nonneg_right hcount' hB
  have htotal : (xs.length : Int)*B =
      (xs.countP near : Int)*B + B*(xs.countP (fun x => !near x) : Int) := by
    have hc' : (xs.length : Int)=(xs.countP near : Int)+(xs.countP (fun x => !near x) : Int) := by omega
    rw [hc',Int.add_mul,Int.mul_comm (xs.countP (fun x => !near x) : Int) B]
  rw [hg] at hmono
  omega

/-- If all sources except one contribute more than twice B, their average
is greater than B as soon as a second source exists. -/
theorem nonroot_average_contradiction {A : Type u} (xs : List A) (hn : xs.Nodup)
    (a x : A) (ha : a∈xs) (hx : x∈xs) (hne : x≠a)
    (B : Int) (hB : 0≤B) (f : A→Int) (hzero : 0≤f a)
    (hfar : ∀ y∈xs, y≠a → 2*B<f y) :
    (xs.length : Int)*B < (xs.map f).sum := by
  classical
  let near : A→Bool := fun y => decide (y=a)
  have hcount : xs.countP near≤1 := by
    have h := count_eq_one_of_mem xs hn a ha
    exact Nat.le_of_eq h
  apply forced_average_contradiction xs hn near x hx (by simp [near,hne]) B hB 1 hcount f
  · intro y hy
    by_cases he : y=a
    · simpa [he] using hzero
    · have h := hfar y hy he; omega
  · intro y hy h
    have hy' : y≠a := by simpa [near] using h
    have hh := hfar y hy hy'
    omega
  · have hh := hfar x hx hne
    simpa using hh

theorem near_leaf_count (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (hn : 2≤vertices.length) (h : Nat) (he : h≤P.e)
    (hex : ∃ z, IsLeaf G z) :
    (minimumDegreeVertices G vertices).countP (fun x => decide (dist G hc a x<h)) ≤
      deficiency P vertices/(P.e-h+1)+1 := by
  classical
  let f := fun x : V => decide (dist G hc a x<h)
  let g := fun x : V => decide (IsLeaf G x ∧ dist G hc a x<h)
  have hle : (minimumDegreeVertices G vertices).countP f ≤ vertices.countP g := by
    unfold minimumDegreeVertices
    rw [List.countP_filter]
    apply List.countP_mono_left
    intro x hx hb
    have hb' := Bool.and_eq_true_iff.mp hb
    have hmin : x∈minimumDegreeVertices G vertices := by
      unfold minimumDegreeVertices
      exact List.mem_filter.mpr ⟨hx,hb'.2⟩
    have hl := (min_degree_iff_leaf hc vertices hv hall hn hex x).mp hmin
    exact decide_eq_true ⟨hl,of_decide_eq_true hb'.1⟩
  have hp := extras_perm P vertices hv hall
  rw [hp.countP_eq g,List.countP_append] at hle
  have hpath : (pathVertices P).countP g≤1 := by
    apply countP_unique_le_one _ _ (geodesic_list_nodup G hc a P.p P.e P.level)
    intro x hx y hy hfx hfy
    have hxx : IsLeaf G x ∧ dist G hc a x<h := of_decide_eq_true hfx
    have hyy : IsLeaf G y ∧ dist G hc a y<h := of_decide_eq_true hfy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have hie : i≤P.e := by have hh := List.mem_range.mp hi; omega
    have hje : j≤P.e := by have hh := List.mem_range.mp hj; omega
    have h1 := leaf_on_path_endpoint P (P.p i) hxx.1 ⟨i,hie,rfl⟩
    have h2 := leaf_on_path_endpoint P (P.p j) hyy.1 ⟨j,hje,rfl⟩
    have hlevel := P.level P.e (by omega)
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact h1.trans h2.symm
      · rw [h2,hlevel] at hyy
        omega
    · rw [h1,hlevel] at hxx
      omega
  have hdef : (P.e-h+1)*(extras P vertices).countP g ≤ deficiency P vertices := by
    have hm := list_sum_mono_nat (extras P vertices)
      (fun x => (P.e-h+1)*(if g x then 1 else 0)) (fun x => P.e-dist G hc a x) (by
        intro x _
        by_cases hg : g x
        · have hh : IsLeaf G x ∧ dist G hc a x<h := of_decide_eq_true hg
          simp only [hg,if_true,Nat.mul_one]
          omega
        · simp [hg])
    rw [list_sum_mul_nat,sum_indicator] at hm
    exact hm
  have hcnt : (extras P vertices).countP g ≤ deficiency P vertices/(P.e-h+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    simpa [Nat.mul_comm] using hdef
  change (minimumDegreeVertices G vertices).countP f ≤ deficiency P vertices/(P.e-h+1)+1
  omega

/-- Concavity of i(n-1-i) on an integer interval. -/
theorem concave_min (n l i r : Int) (hl : l≤i) (hr : i≤r) :
    min (l*(n-1-l)) (r*(n-1-r)) ≤ i*(n-1-i) := by
  by_cases h : i+l≤n-1
  · have hh := Int.mul_nonneg (show 0≤i-l by omega) (show 0≤n-1-i-l by omega)
    have hid : (i-l)*(n-1-i-l)=i*(n-1-i)-l*(n-1-l) := by
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm l i]
      omega
    rw [hid] at hh
    have hmin := Int.min_le_left (l*(n-1-l)) (r*(n-1-r))
    omega
  · have hh := Int.mul_nonneg (show 0≤r-i by omega) (show 0≤i+r-(n-1) by omega)
    have hid : (r-i)*(i+r-(n-1))=i*(n-1-i)-r*(n-1-r) := by
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_comm r i]
      omega
    rw [hid] at hh
    have hmin := Int.min_le_right (l*(n-1-l)) (r*(n-1-r))
    omega

#print axioms sum_if_count
#print axioms count_complement
#print axioms count_eq_one_of_mem
#print axioms forced_average_contradiction
#print axioms nonroot_average_contradiction
#print axioms near_leaf_count
#print axioms concave_min
end TotalDomination
