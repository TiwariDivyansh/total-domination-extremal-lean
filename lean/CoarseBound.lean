import GeodesicExistence
import Arithmetic
namespace TotalDomination
universe u v

theorem nodup_map_inj_on {A : Type u} {B : Type v} (xs : List A) (f : A → B)
    (hn : xs.Nodup) (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have hxy := hi y (List.mem_cons_of_mem x hy) x (by simp) he
      rw [hxy] at hy
      exact hn'.1 hy
    · exact ih hn'.2 (fun a ha b hb => hi a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

theorem nodup_append_disjoint {A : Type u} (xs ys : List A)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hd : ∀ v ∈ xs, v ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hx
    simp only [List.cons_append,List.nodup_cons,List.mem_append]
    constructor
    · intro h
      rcases h with h | h
      · exact hn.1 h
      · exact hd x (by simp) h
    · exact ih hn.2 (fun a ha => hd a (List.mem_cons_of_mem x ha))

theorem perm_of_nodup_members {A : Type u} [DecidableEq A]
    (xs ys : List A) (hx : xs.Nodup) (hy : ys.Nodup)
    (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y ys =>
      have hh := (hm y).mpr (by simp)
      simp at hh
  | cons x xs ih =>
    have hxy := (hm x).mp (by simp)
    have hp : ys.Perm (x :: ys.erase x) := List.perm_cons_erase hxy
    have hn := List.nodup_cons.mp hx
    have hy' := hy.erase x
    have hm' : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := by
      intro a
      rw [List.Nodup.mem_erase_iff hy]
      constructor
      · intro h
        refine ⟨?_,(hm a).mp (List.mem_cons_of_mem x h)⟩
        intro he
        subst a
        exact hn.1 h
      · intro h
        have hh := (hm a).mpr h.2
        rcases List.mem_cons.mp hh with he | hh
        · exact False.elim (h.1 he)
        · exact hh
    exact ((ih (ys.erase x) hn.2 hy' hm').cons x).trans hp.symm

theorem sum_append_nat (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.sum_cons,ih]
    omega

theorem sum_perm_nat {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem range_sum_twice (n : Nat) :
    2*(List.range n).sum + n = n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,sum_append_nat]
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add]
    omega

theorem deficit_sum {A : Type u} (xs : List A) (f : A → Nat) (e : Nat)
    (h : ∀ x ∈ xs, f x ≤ e) :
    (xs.map f).sum + (xs.map (fun x => e-f x)).sum = e*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

variable {V : Type u} (G : Graph V)

theorem geodesic_list_nodup (hc : Connected G) (a : V) (p : Nat → V) (e : Nat)
    (hp : ∀ i, i ≤ e → dist G hc a (p i) = i) :
    ((List.range (e+1)).map p).Nodup := by
  apply nodup_map_inj_on _ _ List.nodup_range
  intro i hi j hj he
  have hie : i ≤ e := by have h := List.mem_range.mp hi; omega
  have hje : j ≤ e := by have h := List.mem_range.mp hj; omega
  have h := congrArg (dist G hc a) he
  rw [hp i hie,hp j hje] at h
  exact h

/-- Vertices on an indexed geodesic, plus the complementary filtered list,
are a permutation of the supplied duplicate-free complete vertex list. -/
theorem path_extra_partition [DecidableEq V] (vertices path : List V)
    (hv : vertices.Nodup) (hp : path.Nodup)
    (hall : ∀ v : V, v ∈ vertices) :
    vertices.Perm (path ++ vertices.filter (fun x => decide (x ∉ path))) := by
  let extra := vertices.filter (fun x => decide (x ∉ path))
  have he : extra.Nodup := by
    exact List.Sublist.nodup List.filter_sublist hv
  have hp' := nodup_append_disjoint path extra hp he (by
    intro v h1 h2
    have h := List.mem_filter.mp h2
    have hh : v ∉ path := of_decide_eq_true h.2
    exact hh h1)
  apply perm_of_nodup_members vertices (path++extra) hv hp'
  intro v
  constructor
  · intro _
    by_cases hh : v ∈ path
    · exact List.mem_append.mpr (Or.inl hh)
    · apply List.mem_append.mpr
      right
      exact List.mem_filter.mpr ⟨hall v,decide_eq_true hh⟩
  · intro _
    exact hall v

/-- Twice the distance-layer sum, with the deficiency term moved to the
left so the statement uses exact natural numbers. -/
theorem layer_sum_formula (hc : Connected G) (a : V) (p : Nat → V)
    (e : Nat) (vertices extra : List V)
    (hperm : vertices.Perm (((List.range (e+1)).map p) ++ extra))
    (hp : ∀ i, i ≤ e → dist G hc a (p i) = i)
    (he : ∀ v ∈ extra, dist G hc a v ≤ e) :
    2*(vertices.map (dist G hc a)).sum +
       2*(extra.map (fun x => e-dist G hc a x)).sum =
       e*(e+1) + 2*e*extra.length := by
  have h1 := sum_perm_nat (hperm.map (dist G hc a))
  rw [List.map_append,sum_append_nat,List.map_map] at h1
  have hpath : (List.range (e+1)).map (dist G hc a ∘ p) = List.range (e+1) := by
    conv => rhs; rw [← List.map_id (List.range (e+1))]
    apply List.map_congr_left
    intro i hi
    exact hp i (by have h := List.mem_range.mp hi; omega)
  rw [hpath] at h1
  have h2 := deficit_sum extra (dist G hc a) e he
  have h3 := range_sum_twice (e+1)
  simp only [Nat.add_mul,Nat.mul_add] at h3
  simp only [Nat.mul_assoc,Nat.mul_add]
  omega

/-- A fully graph-derived, nonsharp upper bound on the root mean distance
minus the size of any total dominating set. The statement is denominator-free:
8 Σ_v d(a,v) ≤ (n-2)^2 + 8(n-1)|S|.
This is the preliminary U_n bound, not the sharp extremal formula. -/
theorem coarse_root_gap (hc : Connected G) (vertices : List V)
    (hv : vertices.Nodup) (hall : ∀ v : V, v ∈ vertices)
    (hn : 2 ≤ vertices.length) (a : V) (S : List V)
    (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) :
    8*((vertices.map (dist G hc a)).sum : Int) ≤
      ((vertices.length : Int)-2)*((vertices.length : Int)-2) +
      8*((vertices.length : Int)-1)*(S.length : Int) := by
  classical
  obtain ⟨e,p,_,hem,hpl,hedge⟩ := eccentric_geodesic_exists G hc a vertices hall
  let path := (List.range (e+1)).map p
  let extra := vertices.filter (fun x => decide (x ∉ path))
  have hperm : vertices.Perm (path ++ extra) :=
    path_extra_partition vertices path hv (geodesic_list_nodup G hc a p e hpl) hall
  have hl := hperm.length_eq
  simp [path] at hl
  have hcount := true_geodesic_domination_lower_bound G hc a p e S ht hq hpl hedge hs
  have hdist := layer_sum_formula G hc a p e vertices extra hperm hpl (fun v _ => hem v)
  let D : Nat := (extra.map (fun x => e-dist G hc a x)).sum
  let n : Int := vertices.length
  let E : Int := e
  let t : Int := S.length
  let Q : Int := (vertices.map (dist G hc a)).sum
  have hni : 2 ≤ n := by omega
  have hdi : 0 ≤ (D : Int) := by omega
  have hci : E+1 ≤ 2*t := by omega
  have hli : (extra.length : Int) = n-E-1 := by omega
  have hdistI : 2*Q + 2*(D : Int) = E*(E+1) + 2*E*(extra.length : Int) := by
    have hh := congrArg Int.ofNat hdist
    simp only [Int.ofNat_add,Int.ofNat_mul] at hh
    exact hh
  rw [hli] at hdistI
  have h := loss_identity_scaled n E t (D : Int)
  have hsq : 0 ≤ (2*E-n)*(2*E-n) := by
    by_cases hsign : 0 ≤ 2*E-n
    · exact Int.mul_nonneg hsign hsign
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hprod : 0 ≤ 4*(n-1)*(2*t-E-1) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have heq : E*(E+1)+2*(n-E-1)*E-2*(D : Int) = 2*Q := by
    have hh : 2*(n-E-1)*E = 2*E*(n-E-1) := by ac_rfl
    rw [hh]
    omega
  rw [heq] at h
  change 8*Q ≤ (n-2)*(n-2)+8*(n-1)*t
  omega

#print axioms nodup_map_inj_on
#print axioms nodup_append_disjoint
#print axioms perm_of_nodup_members
#print axioms sum_append_nat
#print axioms sum_perm_nat
#print axioms range_sum_twice
#print axioms deficit_sum
#print axioms geodesic_list_nodup
#print axioms path_extra_partition
#print axioms layer_sum_formula
#print axioms coarse_root_gap
end TotalDomination
