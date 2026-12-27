import LossProjection
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G} {a : V} (P : EccGeo G hc a)

theorem path_zero_eq_root : P.p 0=a := by
  have h := P.level 0 (by omega)
  exact ((dist_eq_zero_iff G hc a (P.p 0)).mp h).symm

theorem leaf_on_path_endpoint (x : V) (hl : IsLeaf G x) (hp : OnPath P x) :
    x=a ∨ x=P.p P.e := by
  obtain ⟨i,hi,rfl⟩ := hp
  by_cases h0 : i=0
  · subst i
    exact Or.inl (path_zero_eq_root P)
  · by_cases he : i=P.e
    · exact Or.inr (by rw [he])
    · obtain ⟨y,_,hy⟩ := hl
      have hprev := P.edge (i-1) (by omega)
      have hidx : i-1+1=i := by omega
      rw [hidx] at hprev
      have h1 := hy (P.p (i-1)) (G.symm hprev)
      have h2 := hy (P.p (i+1)) (P.edge i (by omega))
      have h := index_injective P (by omega) (by omega) (h1.trans h2.symm)
      omega

theorem leaf_degree_one (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (x : V) (hl : IsLeaf G x) : degree G vertices x=1 := by
  obtain ⟨y,hy,hu⟩ := hl
  unfold degree
  have hle := countP_unique_le_one vertices (edgeBool G x) hv
    (fun u _ v _ h1 h2 => (hu u ((edgeBool_true G x u).mp h1)).trans
      (hu v ((edgeBool_true G x v).mp h2)).symm)
  have hpos := List.countP_pos_iff.mpr ⟨y,hall y,(edgeBool_true G x y).mpr hy⟩
  omega

theorem degree_one_leaf (vertices : List V) (hall : ∀ v : V, v∈vertices)
    (x : V) (h : degree G vertices x=1) : IsLeaf G x := by
  classical
  unfold degree at h
  have hpos : 0 < vertices.countP (edgeBool G x) := by omega
  obtain ⟨y,hy,ha⟩ := List.countP_pos_iff.mp hpos
  refine ⟨y,(edgeBool_true G _ _).mp ha,?_⟩
  intro z hz
  by_cases he : z=y
  · exact he
  · have hh := two_mem_sum_le vertices (fun v => if edgeBool G x v then 1 else 0)
      y z hy (hall z) (Ne.symm he)
    rw [sum_indicator,h] at hh
    simp [ha,(edgeBool_true G _ _).mpr hz] at hh

theorem degree_pos (hc : Connected G) (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (hn : 2≤vertices.length) (x : V) : 0 < degree G vertices x := by
  obtain ⟨y,hy⟩ := connected_nontrivial_has_neighbor G hc vertices hv hn x
  exact List.countP_pos_iff.mpr ⟨y,hall y,(edgeBool_true G x y).mpr hy⟩

/-- If a leaf exists, the minimum-degree source list is exactly the leaf set. -/
theorem min_degree_iff_leaf (hc : Connected G) (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (hn : 2≤vertices.length) (hex : ∃ z, IsLeaf G z) (x : V) :
    x∈minimumDegreeVertices G vertices ↔ IsLeaf G x := by
  classical
  obtain ⟨z,hz⟩ := hex
  have hzdeg := leaf_degree_one (G:=G) vertices hv hall z hz
  unfold minimumDegreeVertices
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have hle := h.2 z
    have hpos := degree_pos (G:=G) hc vertices hv hall hn x
    exact degree_one_leaf (G:=G) vertices hall x (by omega)
  · intro h
    refine ⟨hall x,?_⟩
    intro y
    have h1 := leaf_degree_one (G:=G) vertices hv hall x h
    have h2 := degree_pos (G:=G) hc vertices hv hall hn y
    omega

theorem rootSum_max_min_degree (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (hn : 2≤vertices.length) :
    ∃ a∈minimumDegreeVertices G vertices, ∀ x∈minimumDegreeVertices G vertices,
      rootSum (G:=G) (hc:=hc) vertices x ≤ rootSum (G:=G) (hc:=hc) vertices a := by
  exact list_max_exists _ (rootSum (G:=G) (hc:=hc) vertices)
    (minimum_degree_vertices_nonempty G vertices hall hn)

theorem sum_map_int_add {A : Type u} (xs : List A) (f g : A → Int) :
    (xs.map (fun x => f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_map_int_const {A : Type u} (xs : List A) (c : Int) :
    (xs.map (fun _ => c)).sum=c*(xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Int.ofNat_succ,Int.mul_add,Int.mul_one]; omega

theorem sum_map_int_mul {A : Type u} (xs : List A) (f : A → Int) (c : Int) :
    (xs.map (fun x => c*f x)).sum=c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

theorem sum_map_int_mono {A : Type u} (xs : List A) (f g : A → Int)
    (h : ∀ x∈xs, f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem sum_of_nat_cast {A : Type u} (xs : List A) (f : A → Nat) :
    (xs.map (fun x => (f x : Int))).sum = ((xs.map f).sum : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.map_cons,List.sum_cons,ih,Int.ofNat_add]

theorem sum_map_int_sub {A : Type u} (xs : List A) (f g : A → Int) :
    (xs.map (fun x => f x-g x)).sum=(xs.map f).sum-(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_perm_int {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

/-- A scaled global-loss bound implies that the worst root's loss and the
root-averaging deficit separately obey the same bound. -/
theorem average_loss_decomposed (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (S A : List V) (hn : 2≤vertices.length) (hA : A≠[])
    (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S)
    (hmax : ∀ x∈A, rootSum (G:=G) (hc:=hc) vertices x ≤ rootSum (G:=G) (hc:=hc) vertices a)
    (B : Int)
    (hbound : (A.length : Int)*(((vertices.length : Int)-2)*((vertices.length : Int)-2)
      +8*((vertices.length : Int)-1)*(S.length : Int))-
      8*((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int) ≤ (A.length : Int)*B) :
    let n : Int := vertices.length
    let t : Int := S.length
    let Q : Int := rootSum (G:=G) (hc:=hc) vertices a
    let R : Int := (n-2)*(n-2)+8*(n-1)*t-8*Q
    R≤B ∧ 8*((A.map (fun x => Q-(rootSum (G:=G) (hc:=hc) vertices x : Int))).sum) ≤ (A.length : Int)*B := by
  dsimp
  let n : Int := vertices.length
  let t : Int := S.length
  let Q : Int := rootSum (G:=G) (hc:=hc) vertices a
  let m : Int := A.length
  let R : Int := (n-2)*(n-2)+8*(n-1)*t-8*Q
  let T : Int := (A.map (fun x => Q-(rootSum (G:=G) (hc:=hc) vertices x : Int))).sum
  have hT : 0≤T := by
    have hh := sum_map_int_mono A (fun _ => 0) (fun x => Q-(rootSum (G:=G) (hc:=hc) vertices x : Int))
      (fun x hx => by have h := hmax x hx; dsimp; dsimp [Q]; omega)
    rw [sum_map_int_const,Int.zero_mul] at hh
    exact hh
  have hR' := coarse_root_gap G hc vertices hv hall hn a S ht hq hs
  have hR : 0≤R := by
    change 8*Q≤(n-2)*(n-2)+8*(n-1)*t at hR'
    omega
  have hm : 0<m := by
    cases A with
    | nil => contradiction
    | cons x xs => simp [m]
  have hT_eq : T = Q*m-((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int) := by
    unfold T
    rw [sum_map_int_sub,sum_map_int_const,sum_of_nat_cast]
  have hsplit : m*R+8*T≤m*B := by
    change m*(((n-2)*(n-2)+8*(n-1)*t))-8*((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int)≤m*B at hbound
    rw [hT_eq]
    have heq' : m*R+8*(Q*m-((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int))=
      m*((n-2)*(n-2)+8*(n-1)*t)-8*((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int) := by
      unfold R
      rw [Int.mul_sub,Int.mul_sub]
      have hcancel : m*(8*Q)=8*(Q*m) := by ac_rfl
      rw [hcancel]
      omega
    rw [heq']
    exact hbound
  have hprod : 0≤m*R := Int.mul_nonneg (by omega) hR
  have hRB : R≤B := by
    by_cases hh : R≤B
    · exact hh
    · have hlt := Int.mul_lt_mul_of_pos_left (show B<R by omega) hm
      omega
  change R≤B ∧ 8*T≤m*B
  exact ⟨hRB,by omega⟩

#print axioms path_zero_eq_root
#print axioms leaf_on_path_endpoint
#print axioms leaf_degree_one
#print axioms degree_one_leaf
#print axioms degree_pos
#print axioms min_degree_iff_leaf
#print axioms rootSum_max_min_degree
#print axioms sum_map_int_add
#print axioms sum_map_int_const
#print axioms sum_map_int_mul
#print axioms sum_map_int_mono
#print axioms sum_of_nat_cast
#print axioms sum_map_int_sub
#print axioms sum_perm_int
#print axioms average_loss_decomposed
end TotalDomination
