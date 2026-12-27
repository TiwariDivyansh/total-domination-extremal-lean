import FiniteSharp
namespace TotalDomination
universe u
variable {V : Type u}

theorem involution_even (xs : List V) (hn : xs.Nodup) (f : V→V)
    (hm : ∀ x∈xs, f x∈xs) (hi : ∀ x∈xs, f (f x)=x)
    (hf : ∀ x∈xs, f x≠x) : xs.length%2=0 := by
  classical
  induction hlen : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp at hlen; omega
    | cons x ys =>
      have hx : x∈x::ys := by simp
      have hfx := hm x hx
      have hfxn := hf x hx
      have hxy : f x∈ys := (List.mem_cons.mp hfx).resolve_left hfxn
      let zs := ys.erase (f x)
      have hys := (List.nodup_cons.mp hn).2
      have hzs := hys.erase (f x)
      have hmem : ∀ y∈zs, y∈x::ys ∧ y≠x ∧ y≠f x := by
        intro y hy
        have hh := (List.Nodup.mem_erase_iff hys).mp hy
        refine ⟨List.mem_cons_of_mem x hh.2,?_,hh.1⟩
        intro he; subst y
        exact (List.nodup_cons.mp hn).1 hh.2
      have hclosed : ∀ y∈zs, f y∈zs := by
        intro y hy
        obtain ⟨hy',hyx,hyfx⟩ := hmem y hy
        have hfym := hm y hy'
        have hfyx : f y≠x := by
          intro he
          have hh := hi y hy'
          rw [he] at hh
          exact hyfx hh.symm
        have hfyfx : f y≠f x := by
          intro he
          have hh := hi y hy'
          rw [he,hi x hx] at hh
          exact hyx hh.symm
        exact (List.Nodup.mem_erase_iff hys).mpr ⟨hfyfx,(List.mem_cons.mp hfym).resolve_left hfyx⟩
      have hlen' := (List.perm_cons_erase hxy).length_eq
      change ys.length=zs.length+1 at hlen'
      have hlt : zs.length<n := by simp at hlen; omega
      have hrec := ih zs.length hlt zs hzs hclosed
        (fun y hy => hi y (hmem y hy).1) (fun y hy => hf y (hmem y hy).1) rfl
      simp only [List.length_cons] at hlen
      omega

theorem involution_perm (xs : List V) (hn : xs.Nodup) (f : V→V)
    (hm : ∀ x∈xs, f x∈xs) (hi : ∀ x∈xs, f (f x)=x) :
    (xs.map f).Perm xs := by
  classical
  have hnd := nodup_map_inj_on xs f hn (by
    intro x hx y hy he
    have hh := congrArg f he
    rw [hi x hx,hi y hy] at hh
    exact hh)
  apply perm_of_nodup_members _ _ hnd hn
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hm y hy
  · intro hx
    exact List.mem_map.mpr ⟨f x,hm x hx,hi x hx⟩

theorem involution_deficit (xs : List V) (hn : xs.Nodup) (f : V→V) (D : V→Nat)
    (hm : ∀ x∈xs, f x∈xs) (hi : ∀ x∈xs, f (f x)=x)
    (hD : ∀ x∈xs, 1≤D x+D (f x)) :
    xs.length≤2*(xs.map D).sum := by
  have hp := sum_perm_nat ((involution_perm xs hn f hm hi).map D)
  rw [List.map_map] at hp
  have h := list_sum_mono_nat xs (fun _ => 1) (fun x => D x+D (f x)) hD
  rw [list_sum_const_nat,Nat.one_mul,sum_map_add] at h
  have hh : (xs.map (fun x => D (f x))).sum = (xs.map D).sum := hp
  omega

#print axioms involution_even
#print axioms involution_perm
#print axioms involution_deficit
end TotalDomination
