import Incidence
namespace TotalDomination
universe u
variable {V : Type u} (G : Graph V)

theorem walk_has_indexed_vertices {x y : V} {l : Nat}
    (hw : WalkLen G x y l) :
    ∃ p : Nat → V, p 0 = x ∧ p l = y ∧
      ∀ i, i < l → G.adj (p i) (p (i+1)) := by
  induction hw with
  | nil x =>
    refine ⟨fun _ => x,rfl,rfl,?_⟩
    intro i hi
    omega
  | @cons a b c k hab hw ih =>
    obtain ⟨q,hq0,hqk,hqe⟩ := ih
    let p : Nat → V := fun i => if i = 0 then a else q (i-1)
    refine ⟨p,by simp [p],by simpa [p] using hqk,?_⟩
    intro i hi
    cases i with
    | zero => simpa [p,hq0] using hab
    | succ i =>
      have hh := hqe i (by omega)
      simpa [p] using hh

theorem shortest_has_geodesic (hc : Connected G) (a b : V) :
    ∃ p : Nat → V, p 0 = a ∧ p (dist G hc a b) = b ∧
      (∀ i, i ≤ dist G hc a b → dist G hc a (p i) = i) ∧
      (∀ i, i < dist G hc a b → G.adj (p i) (p (i+1))) := by
  let e := dist G hc a b
  obtain ⟨p,hp0,hpe,hedge⟩ := walk_has_indexed_vertices G (dist_shortest G hc a b).1
  refine ⟨p,hp0,hpe,?_,hedge⟩
  intro i hi
  have hw := path_walk_between G p e 0 i hedge (by omega)
  simp only [Nat.zero_add,hp0] at hw
  have hf := path_walk_between G p e i (e-i) hedge (by omega)
  have hei : i+(e-i)=e := by omega
  rw [hei,hpe] at hf
  have h1 := (dist_shortest G hc a (p i)).2 _ hw
  have h2 := (dist_shortest G hc (p i) b).2 _ hf
  have h3 := dist_triangle G hc a (p i) b
  change e ≤ _ at h3
  omega

theorem list_max_exists (xs : List V) (f : V → Nat) (hn : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, f y ≤ f x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x,by simp,by simp⟩
    | cons y ys =>
      obtain ⟨m,hm,hmax⟩ := ih (by simp)
      by_cases hh : f x ≤ f m
      · refine ⟨m,List.mem_cons_of_mem x hm,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hh
        · exact hmax z hz
      · refine ⟨x,by simp,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · have h := hmax z hz
          omega

theorem eccentric_geodesic_exists (hc : Connected G) (a : V)
    (vertices : List V) (hall : ∀ v : V, v ∈ vertices) :
    ∃ (e : Nat) (p : Nat → V), p 0 = a ∧
      (∀ v : V, dist G hc a v ≤ e) ∧
      (∀ i, i ≤ e → dist G hc a (p i) = i) ∧
      (∀ i, i < e → G.adj (p i) (p (i+1))) := by
  have hn : vertices ≠ [] := by
    intro h
    have ha := hall a
    rw [h] at ha
    simp at ha
  obtain ⟨b,_,hmax⟩ := list_max_exists vertices (dist G hc a) hn
  obtain ⟨p,h0,_,hl,he⟩ := shortest_has_geodesic G hc a b
  exact ⟨dist G hc a b,p,h0,fun v => hmax v (hall v),hl,he⟩

/-- For every pair of vertices the distance plus one is bounded by twice
the size of any total dominating list; the geodesic is constructed, not assumed. -/
theorem distance_domination_bound (hc : Connected G) (a b : V)
    (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) : dist G hc a b + 1 ≤ 2*S.length := by
  obtain ⟨p,_,_,hp,hedge⟩ := shortest_has_geodesic G hc a b
  exact true_geodesic_domination_lower_bound G hc a p (dist G hc a b) S ht hq hp hedge hs

#print axioms walk_has_indexed_vertices
#print axioms shortest_has_geodesic
#print axioms list_max_exists
#print axioms eccentric_geodesic_exists
#print axioms distance_domination_bound
end TotalDomination
