import Graph

namespace TotalDomination
universe u
variable {V : Type u} (G : Graph V)

/-- A walk of exactly l edges, defined purely through adjacency. -/
inductive WalkLen : V → V → Nat → Prop where
  | nil (x : V) : WalkLen x x 0
  | cons {x y z : V} {l : Nat} :
      G.adj x y → WalkLen y z l → WalkLen x z (l+1)

def Shortest (x y : V) (l : Nat) : Prop :=
  WalkLen G x y l ∧ ∀ k, WalkLen G x y k → l ≤ k

theorem WalkLen.append {x y z : V} {l m : Nat}
    (h : WalkLen G x y l) (h' : WalkLen G y z m) :
    WalkLen G x z (l+m) := by
  induction h with
  | nil _ => simpa using h'
  | @cons a b c k hab hbc ih =>
    have hh := WalkLen.cons (G := G) hab (ih h')
    have he : k + 1 + m = k + m + 1 := by omega
    rw [he]
    exact hh

theorem WalkLen.reverse {x y : V} {l : Nat}
    (h : WalkLen G x y l) : WalkLen G y x l := by
  induction h with
  | nil _ => exact WalkLen.nil _
  | @cons a b c k hab _ ih =>
    have hba : WalkLen G b a 1 := WalkLen.cons (G := G) (G.symm hab) (WalkLen.nil a)
    exact WalkLen.append G ih hba

theorem WalkLen.zero_eq {x y : V} (h : WalkLen G x y 0) : x = y := by
  cases h
  rfl

theorem shortest_exists_of_walk {x y : V} {m : Nat}
    (hm : WalkLen G x y m) : ∃ l, Shortest G x y l := by
  classical
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ k < m, WalkLen G x y k
    · obtain ⟨k,hk,hw⟩ := h
      exact ih k hk hw
    · refine ⟨m,hm,?_⟩
      intro k hw
      by_cases hk : k < m
      · exact False.elim (h ⟨k,hk,hw⟩)
      · omega

/-- Connectedness expressed by existence of a walk between arbitrary vertices. -/
def Connected : Prop := ∀ x y : V, ∃ l, WalkLen G x y l

theorem shortest_exists (hc : Connected G) (x y : V) :
    ∃ l, Shortest G x y l := by
  obtain ⟨m,hm⟩ := hc x y
  exact shortest_exists_of_walk G hm

/-- The actual shortest-walk distance, not an unconstrained numerical label. -/
noncomputable def dist (hc : Connected G) (x y : V) : Nat :=
  Classical.choose (shortest_exists G hc x y)

theorem dist_shortest (hc : Connected G) (x y : V) :
    Shortest G x y (dist G hc x y) :=
  Classical.choose_spec (shortest_exists G hc x y)

theorem dist_symm (hc : Connected G) (x y : V) :
    dist G hc x y = dist G hc y x := by
  have hx := dist_shortest G hc x y
  have hy := dist_shortest G hc y x
  have h1 := hx.2 _ (WalkLen.reverse G hy.1)
  have h2 := hy.2 _ (WalkLen.reverse G hx.1)
  omega

theorem dist_triangle (hc : Connected G) (x y z : V) :
    dist G hc x z ≤ dist G hc x y + dist G hc y z := by
  exact (dist_shortest G hc x z).2 _ (WalkLen.append G
    (dist_shortest G hc x y).1 (dist_shortest G hc y z).1)

theorem dist_self (hc : Connected G) (x : V) : dist G hc x x = 0 := by
  have h := (dist_shortest G hc x x).2 0 (WalkLen.nil x)
  omega

theorem dist_eq_zero_iff (hc : Connected G) (x y : V) :
    dist G hc x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hw := (dist_shortest G hc x y).1
    rw [h] at hw
    exact WalkLen.zero_eq G hw
  · intro h
    subst y
    exact dist_self G hc x

theorem edge_dist_one (hc : Connected G) {x y : V} (h : G.adj x y) :
    dist G hc x y = 1 := by
  have hx : x ≠ y := by
    intro he
    subst y
    exact G.loopless x h
  have hle := (dist_shortest G hc x y).2 1
    (WalkLen.cons (G := G) h (WalkLen.nil y))
  have hn : dist G hc x y ≠ 0 := fun hz => hx ((dist_eq_zero_iff G hc x y).mp hz)
  omega

theorem shortest_levels_compatible (hc : Connected G) (a : V) :
    LevelCompatible G (dist G hc a) := by
  intro x y h
  have h1 := dist_triangle G hc a x y
  have h2 := dist_triangle G hc a y x
  rw [edge_dist_one G hc h] at h1
  rw [edge_dist_one G hc (G.symm h)] at h2
  omega

/-- A shortest path indexed by its root distances. All its pairwise distances
are the index differences. This follows from walking along its edges and the
triangle inequality, rather than being a separate distance hypothesis. -/
theorem path_walk_between (p : Nat → V) (e i k : Nat)
    (hp : ∀ j, j < e → G.adj (p j) (p (j+1)))
    (hik : i+k ≤ e) : WalkLen G (p i) (p (i+k)) k := by
  induction k generalizing i with
  | zero => simpa using WalkLen.nil (G := G) (p i)
  | succ k ih =>
    have ht := ih (i+1) (by omega)
    have hstep := WalkLen.cons (G := G) (hp i (by omega)) ht
    have he : i+1+k = i+(k+1) := by omega
    rw [he] at hstep
    exact hstep

theorem geodesic_pair_distance (hc : Connected G) (a : V) (p : Nat → V)
    (e i j : Nat) (hi : i ≤ j) (hj : j ≤ e)
    (hp : ∀ l, l < e → G.adj (p l) (p (l+1)))
    (hl : ∀ l, l ≤ e → dist G hc a (p l) = l) :
    dist G hc (p i) (p j) = j-i := by
  have hw := path_walk_between G p e i (j-i) hp (by omega)
  have he : i+(j-i) = j := by omega
  rw [he] at hw
  have hupper := (dist_shortest G hc (p i) (p j)).2 _ hw
  have hlower := dist_triangle G hc a (p i) (p j)
  rw [hl i (by omega),hl j hj] at hlower
  omega

theorem true_geodesic_extra_unique (hc : Connected G)
    (a : V) (p : Nat → V) (e : Nat) (x : V)
    (ht : TriangleFree G) (hq : FourCycleFree G)
    (hp : ∀ i, i ≤ e → dist G hc a (p i) = i)
    (hedge : ∀ i, i < e → G.adj (p i) (p (i+1)))
    (hx : ∀ i, i ≤ e → x ≠ p i) (i j : Nat)
    (hi : i ≤ e) (hj : j ≤ e)
    (hxi : G.adj x (p i)) (hxj : G.adj x (p j)) : i = j :=
  extra_has_at_most_one_path_neighbor G p (dist G hc a) e x ht hq
    (shortest_levels_compatible G hc a) hp hedge hx i j hi hj hxi hxj

#print axioms WalkLen.append
#print axioms WalkLen.reverse
#print axioms WalkLen.zero_eq
#print axioms shortest_exists_of_walk
#print axioms shortest_exists
#print axioms dist_shortest
#print axioms dist_symm
#print axioms dist_triangle
#print axioms dist_self
#print axioms dist_eq_zero_iff
#print axioms edge_dist_one
#print axioms shortest_levels_compatible
#print axioms path_walk_between
#print axioms geodesic_pair_distance
#print axioms true_geodesic_extra_unique
end TotalDomination
