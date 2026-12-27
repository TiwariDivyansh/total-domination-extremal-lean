import HalfSlack
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

noncomputable def pathVertices : List V := (List.range (P.e+1)).map P.p
noncomputable def extras (vertices : List V) : List V := by
  classical
  exact vertices.filter (fun x => decide (x ∉ pathVertices P))
noncomputable def deficiency (vertices : List V) : Nat :=
  ((extras P vertices).map (fun x => P.e-dist G hc a x)).sum
noncomputable def rootSum (vertices : List V) (x : V) : Nat :=
  (vertices.map (dist G hc x)).sum

theorem extras_perm (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices) :
    vertices.Perm (pathVertices P ++ extras P vertices) := by
  classical
  exact path_extra_partition vertices _ hv (geodesic_list_nodup G hc a P.p P.e P.level) hall

theorem path_len (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices) :
    vertices.length = P.e+1 + (extras P vertices).length := by
  have h := (extras_perm P vertices hv hall).length_eq
  simpa [pathVertices] using h

theorem root_exact_loss (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (S : List V) :
    let n : Int := vertices.length
    let e : Int := P.e
    let t : Int := S.length
    let D : Int := deficiency P vertices
    (n-2)*(n-2) + 8*(n-1)*t - 8*(rootSum (G:=G) (hc:=hc) vertices a : Int) =
      (2*e-n)*(2*e-n)+4*(n-1)*(2*t-e-1)+8*D := by
  dsimp
  have hp := extras_perm P vertices hv hall
  have hl := path_len P vertices hv hall
  have hd := layer_sum_formula G hc a P.p P.e vertices (extras P vertices) hp P.level
    (fun x _ => P.maximal x)
  let n : Int := vertices.length
  let e : Int := P.e
  let t : Int := S.length
  let D : Int := deficiency P vertices
  let Q : Int := rootSum (G:=G) (hc:=hc) vertices a
  have hli : (extras P vertices).length = vertices.length-(P.e+1) := by omega
  have hli' : ((extras P vertices).length : Int)=n-e-1 := by omega
  have hd' : 2*Q+2*D=e*(e+1)+2*e*((extras P vertices).length : Int) := by
    have h := congrArg Int.ofNat hd
    simp only [Int.ofNat_add,Int.ofNat_mul] at h
    exact h
  rw [hli'] at hd'
  have h := loss_identity_scaled n e t D
  have heq : e*(e+1)+2*(n-e-1)*e-2*D=2*Q := by
    have hh : 2*(n-e-1)*e=2*e*(n-e-1) := by ac_rfl
    rw [hh]
    omega
  rw [heq] at h
  change (n-2)*(n-2)+8*(n-1)*t-8*Q = (2*e-n)*(2*e-n)+4*(n-1)*(2*t-e-1)+8*D
  omega

/-- Minimum distance to a path, constructed via strong induction on a candidate
distance. This does not assume a projection exists as an extra graph axiom. -/
theorem nearest_path_exists (x : V) : ∃ i ≤ P.e, ∀ j≤P.e,
    dist G hc x (P.p i) ≤ dist G hc x (P.p j) := by
  have h : ∀ k, (∃ i≤P.e, dist G hc x (P.p i)=k) →
      ∃ i≤P.e, ∀ j≤P.e, dist G hc x (P.p i) ≤ dist G hc x (P.p j) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hex
      obtain ⟨i,hi,heq⟩ := hex
      by_cases hlow : ∃ j≤P.e, dist G hc x (P.p j)<k
      · obtain ⟨j,hj,hlt⟩ := hlow
        exact ih _ hlt ⟨j,hj,rfl⟩
      · refine ⟨i,hi,?_⟩
        intro j hj
        by_cases h' : dist G hc x (P.p j)<k
        · exact False.elim (hlow ⟨j,hj,h'⟩)
        · omega
  exact h _ ⟨0,by omega,rfl⟩

noncomputable def nearIndex (x : V) : Nat := Classical.choose (nearest_path_exists P x)
noncomputable def delta (x : V) : Nat := dist G hc x (P.p (nearIndex P x))

theorem nearIndex_le (x : V) : nearIndex P x ≤ P.e :=
  (Classical.choose_spec (nearest_path_exists P x)).1

theorem delta_min (x : V) (i : Nat) (hi : i≤P.e) :
    delta P x ≤ dist G hc x (P.p i) :=
  (Classical.choose_spec (nearest_path_exists P x)).2 i hi

theorem delta_path_zero (i : Nat) (hi : i≤P.e) : delta P (P.p i)=0 := by
  have h := delta_min P (P.p i) i hi
  rw [dist_self] at h
  omega

theorem small_slack_delta (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length ≤ P.e+3) (x : V) : delta P x ≤ 2 := by
  obtain ⟨i,hi,h⟩ := small_slack_all_near P S ht hq hs hsl x
  have h' := delta_min P x i hi
  omega

theorem zero_slack_delta (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1) (x : V) : delta P x ≤ 1 := by
  obtain ⟨i,hi,h⟩ := zero_slack_all_near P S ht hq hs hz x
  have h' := delta_min P x i hi
  omega

theorem geodesic_pair_gap (i j : Nat) (hi : i≤P.e) (hj : j≤P.e) :
    dist G hc (P.p i) (P.p j)=gap i j := by
  by_cases h : i≤j
  · rw [geodesic_pair_distance G hc a P.p P.e i j h hj P.edge P.level]
    unfold gap
    omega
  · rw [dist_symm G hc (P.p i) (P.p j),
        geodesic_pair_distance G hc a P.p P.e j i (by omega) hi P.edge P.level]
    unfold gap
    omega

/-- The manuscript's projection estimate instantiated with actual shortest
walk distances and genuine nearest path vertices. -/
theorem true_projection_bound (x y : V) :
    dist G hc x y ≤ gap (dist G hc a x) (dist G hc a y) + 2*delta P x+2*delta P y := by
  let M : Distance V := ⟨dist G hc,dist_symm G hc,dist_triangle G hc⟩
  let i := nearIndex P x
  let j := nearIndex P y
  have hi := nearIndex_le P x
  have hj := nearIndex_le P y
  have hp : M.d (P.p i) (P.p j)=gap (M.d a (P.p i)) (M.d a (P.p j)) := by
    change dist G hc (P.p i) (P.p j)=gap (dist G hc a (P.p i)) (dist G hc a (P.p j))
    rw [P.level i hi,P.level j hj]
    exact geodesic_pair_gap P i j hi hj
  exact projection_bound M a x y (P.p i) (P.p j) hp

theorem list_sum_mono_nat {A : Type u} (xs : List A) (f g : A → Nat)
    (h : ∀ x∈xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem list_sum_mul_nat {A : Type u} (xs : List A) (f : A → Nat) (c : Nat) :
    (xs.map (fun x => c*f x)).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem list_sum_const_nat {A : Type u} (xs : List A) (c : Nat) :
    (xs.map (fun _ => c)).sum = c*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ]
    omega


theorem reversed_range_sum (i e : Nat) (hi : i≤e) :
    2*((List.range (e+1)).map (fun j => i-j)).sum = i*(i+1) := by
  induction e generalizing i with
  | zero =>
    have h : i=0 := by omega
    subst i
    decide
  | succ e ih =>
    by_cases h : i≤e
    · have hrec := ih i h
      have hzero : i-(e+1)=0 := by omega
      rw [show e+1+1=e+2 by omega,List.range_succ,List.map_append,sum_append_nat]
      simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,hzero,Nat.zero_add,Nat.add_zero]
      exact hrec
    · have he : i=e+1 := by omega
      subst i
      have hrec := ih e (by omega)
      rw [show e+1+1=e+2 by omega,List.range_succ,List.map_append,sum_append_nat]
      simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.sub_self,Nat.add_zero]
      have hmap : (List.range (e+1)).map (fun j => e+1-j) =
          (List.range (e+1)).map (fun j => (e-j)+1) := by
        apply List.map_congr_left
        intro j hj
        have h' := List.mem_range.mp hj
        omega
      rw [hmap,sum_map_add,list_sum_const_nat,List.length_range]
      have hrec' : 2*((List.range (e+1)).map (HSub.hSub e)).sum=e*(e+1) := hrec
      simp only [Nat.mul_add,Nat.add_mul] at *
      omega

theorem positive_part_sum_le (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (i : Nat) (hi : i≤P.e) :
    2*(vertices.map (fun y => i-dist G hc a y)).sum ≤ i*(i+1)+2*deficiency P vertices := by
  have hp := extras_perm P vertices hv hall
  have h := sum_perm_nat (hp.map (fun y => i-dist G hc a y))
  rw [List.map_append,sum_append_nat] at h
  unfold pathVertices at h
  rw [List.map_map] at h
  have hmap : (List.range (P.e+1)).map ((fun y => i-dist G hc a y) ∘ P.p) =
      (List.range (P.e+1)).map (fun j => i-j) := by
    apply List.map_congr_left
    intro j hj
    have hj' : j≤P.e := by have hh := List.mem_range.mp hj; omega
    simp [P.level j hj']
  rw [hmap] at h
  have h1 := reversed_range_sum i P.e hi
  have h2 := list_sum_mono_nat (extras P vertices) (fun y => i-dist G hc a y)
    (fun y => P.e-dist G hc a y) (fun y _ => Nat.sub_le_sub_right hi (dist G hc a y))
  unfold deficiency
  omega

theorem delta_sum_bound (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (c : Nat) (h : ∀ v, delta P v ≤ c) :
    (vertices.map (delta P)).sum ≤ c*(extras P vertices).length := by
  have hp := extras_perm P vertices hv hall
  have hh := sum_perm_nat (hp.map (delta P))
  rw [List.map_append,sum_append_nat] at hh
  unfold pathVertices at hh
  rw [List.map_map] at hh
  have hmap : (List.range (P.e+1)).map (delta P ∘ P.p) =
      (List.range (P.e+1)).map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    exact delta_path_zero P i (by have h' := List.mem_range.mp hi; omega)
  rw [hmap,list_sum_const_nat,Nat.zero_mul,Nat.zero_add] at hh
  have hmono := list_sum_mono_nat (extras P vertices) (delta P) (fun _ => c) (fun x _ => h x)
  rw [list_sum_const_nat] at hmono
  omega

/-- Exact summed projection bound of the paper, stated without division.
The deficiency is computed from the actual complementary vertex list. -/
theorem true_summed_projection (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (x : V) :
    let n : Int := vertices.length
    let i : Int := dist G hc a x
    (rootSum (G:=G) (hc:=hc) vertices a : Int)-(rootSum (G:=G) (hc:=hc) vertices x : Int) ≥
      i*(n-1-i)-2*(deficiency P vertices : Int)-2*n*(delta P x : Int)-
      2*((vertices.map (delta P)).sum : Int) := by
  let i := dist G hc a x
  have hm : ∀ y∈vertices, dist G hc x y + i ≤
      dist G hc a y + 2*(i-dist G hc a y)+2*delta P x+2*delta P y := by
    intro y _
    have h := true_projection_bound P x y
    unfold gap at h
    omega
  have hsum := list_sum_mono_nat vertices
    (fun y => dist G hc x y+i)
    (fun y => dist G hc a y+2*(i-dist G hc a y)+2*delta P x+2*delta P y) hm
  simp only [sum_map_add,list_sum_mul_nat,list_sum_const_nat] at hsum
  have hpart := positive_part_sum_le P vertices hv hall i (P.maximal x)
  let n : Int := vertices.length
  let I : Int := i
  let D : Int := deficiency P vertices
  let Qa : Int := rootSum (G:=G) (hc:=hc) vertices a
  let Qx : Int := rootSum (G:=G) (hc:=hc) vertices x
  let Z : Int := delta P x
  let Zs : Int := (vertices.map (delta P)).sum
  let H : Int := (vertices.map (fun y => i-dist G hc a y)).sum
  have hsum' : Qx+I*n ≤ Qa+2*H+(2*Z)*n+2*Zs := by
    have hh := Int.ofNat_le.mpr hsum
    simp only [Int.ofNat_add,Int.ofNat_mul] at hh
    simpa only [Int.mul_assoc] using hh
  have hpart' : 2*H ≤ I*(I+1)+2*D := by
    have hh := Int.ofNat_le.mpr hpart
    simp only [Int.ofNat_add,Int.ofNat_mul] at hh
    exact hh
  have hprod : I*n-I*(I+1)=I*(n-1-I) := by
    simp only [Int.mul_add,Int.mul_sub,Int.mul_one]
    omega
  have hmul : 2*Z*n = 2*n*Z := by ac_rfl
  change Qa-Qx ≥ I*(n-1-I)-2*D-2*n*Z-2*Zs
  omega

#print axioms extras_perm
#print axioms path_len
#print axioms root_exact_loss
#print axioms nearest_path_exists
#print axioms nearIndex_le
#print axioms delta_min
#print axioms delta_path_zero
#print axioms small_slack_delta
#print axioms zero_slack_delta
#print axioms geodesic_pair_gap
#print axioms true_projection_bound
#print axioms list_sum_mono_nat
#print axioms list_sum_mul_nat
#print axioms list_sum_const_nat
#print axioms reversed_range_sum
#print axioms positive_part_sum_le
#print axioms delta_sum_bound
#print axioms true_summed_projection
end TotalDomination
