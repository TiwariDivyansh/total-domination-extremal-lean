import Lean

namespace TotalDomination
universe u

/-- Minimal graph interface used for the local geometric arguments. -/
structure Graph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {v w}, adj v w → adj w v
  loopless : ∀ v, ¬ adj v v

variable {V : Type u} (G : Graph V)

def TriangleFree : Prop :=
  ∀ a b c, G.adj a b → G.adj b c → G.adj c a → False

def FourCycleFree : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d →
    G.adj a b → G.adj b c → G.adj c d → G.adj d a → False

/-- Every edge changes its root distance by at most one. -/
def LevelCompatible (level : V → Nat) : Prop :=
  ∀ v w, G.adj v w → level v ≤ level w + 1 ∧ level w ≤ level v + 1

/-- Geodesic vertices are one unit apart, with their distance labels equal
to their indices. If a vertex outside the geodesic touches two distinct path
vertices, their indices differ by 1 (triangle), 2 (four-cycle), or more
(violates the edge-distance condition). -/
theorem extra_has_at_most_one_path_neighbor
    (p : Nat → V) (level : V → Nat) (e : Nat) (x : V)
    (ht : TriangleFree G) (hq : FourCycleFree G)
    (hl : LevelCompatible G level)
    (hp : ∀ i, i ≤ e → level (p i) = i)
    (hedge : ∀ i, i < e → G.adj (p i) (p (i+1)))
    (hx : ∀ i, i ≤ e → x ≠ p i)
    (i j : Nat) (hi : i ≤ e) (hj : j ≤ e)
    (hxi : G.adj x (p i)) (hxj : G.adj x (p j)) :
    i = j := by
  have ordered : ∀ l r, l ≤ e → r ≤ e → l < r →
      G.adj x (p l) → G.adj x (p r) → False := by
    intro l r hle hre hlt hxl hxr
    have h1 := hl x (p l) hxl
    have h2 := hl x (p r) hxr
    rw [hp l hle] at h1
    rw [hp r hre] at h2
    have diff : r = l+1 ∨ r = l+2 := by omega
    rcases diff with h | h
    · subst r
      exact ht x (p l) (p (l+1)) hxl (hedge l (by omega)) (G.symm hxr)
    · subst r
      have hl2 : l+1 ≤ e := by omega
      have hne : p l ≠ p (l+2) := by
        intro eq
        have he := congrArg level eq
        rw [hp l hle, hp (l+2) hre] at he
        omega
      exact hq x (p l) (p (l+1)) (p (l+2))
        (hx (l+1) hl2) hne hxl (hedge l (by omega))
        (hedge (l+1) (by omega)) (G.symm hxr)
  by_cases hlt : i < j
  · exact False.elim (ordered i j hi hj hlt hxi hxj)
  · by_cases hgt : j < i
    · exact False.elim (ordered j i hj hi hgt hxj hxi)
    · omega

/-- Two distinct unselected vertices with a common selected support cannot
be adjacent. -/
theorem common_support_forbids_edge
    (ht : TriangleFree G) (u v a : V)
    (hu : G.adj u a) (hv : G.adj v a) : ¬ G.adj u v := by
  intro huv
  exact ht u v a huv hv (G.symm hu)

/-- Adjacent supports forbid an edge whenever the four vertices form
the indicated distinct opposite pairs. -/
theorem adjacent_supports_forbid_edge
    (hq : FourCycleFree G) (u v a b : V)
    (h₁ : u ≠ b) (h₂ : v ≠ a)
    (hu : G.adj u a) (hv : G.adj v b) (hab : G.adj a b) :
    ¬ G.adj u v := by
  intro huv
  exact hq u v b a h₁ h₂ huv hv (G.symm hab) (G.symm hu)

/-- Distinct neighbors with the same support produce a forbidden four-cycle. -/
theorem one_neighbor_per_support
    (hq : FourCycleFree G) (x u v a : V)
    (hx : x ≠ a) (huv : u ≠ v)
    (hxu : G.adj x u) (hxv : G.adj x v)
    (hua : G.adj u a) (hva : G.adj v a) : False := by
  exact hq x u a v hx huv hxu hua (G.symm hva) (G.symm hxv)

#print axioms extra_has_at_most_one_path_neighbor
#print axioms common_support_forbids_edge
#print axioms adjacent_supports_forbid_edge
#print axioms one_neighbor_per_support

end TotalDomination
