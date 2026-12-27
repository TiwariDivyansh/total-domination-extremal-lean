import WitnessGraph
namespace TotalDomination
namespace ThetaVertex
variable {L r : Nat}

def root (hL : 0<L) : ThetaVertex L r := .tail ⟨0,hL⟩

theorem level_zero (odd : Bool) (hL : 0<L) (y : ThetaVertex L r) :
    level odd y=0 ↔ y=root hL := by
  cases odd <;> cases y <;> simp [level,root,Fin.ext_iff] <;>
    (try split) <;> omega

/-- Every positive label has an actual predecessor one level nearer the root. -/
theorem predecessor (odd : Bool) (hL : 0<L) (hr : 0<r) (y : ThetaVertex L r)
    (hy : 0<level odd y) :
    ∃ z : ThetaVertex L r, (graph L r odd).adj y z ∧ level odd z+1=level odd y := by
  let last : Fin L := ⟨L-1,by omega⟩
  let j0 : Fin r := ⟨0,hr⟩
  cases odd
  · cases y with
    | tail i =>
      have hi : 0<i.val := by simpa [level] using hy
      let j : Fin L := ⟨i.val-1,by have hh := i.isLt; omega⟩
      exact ⟨.tail j,by simp [graph,adj,j]; omega,by simp [level,j]; omega⟩
    | x => exact ⟨.short,by simp [graph,adj],by simp [level]⟩
    | u => exact ⟨.short,by simp [graph,adj],by simp [level]⟩
    | short => exact ⟨.tail last,by simp [graph,adj,last]; omega,by simp [level,last]; omega⟩
    | left j => exact ⟨.x,by simp [graph,adj],by simp [level] <;> omega⟩
    | right j => exact ⟨.u,by simp [graph,adj],by simp [level] <;> omega⟩
  · cases y with
    | tail i =>
      have hi : 0<i.val := by simpa [level] using hy
      let j : Fin L := ⟨i.val-1,by have hh := i.isLt; omega⟩
      exact ⟨.tail j,by simp [graph,adj,j]; omega,by simp [level,j]; omega⟩
    | x => exact ⟨.left j0,by simp [graph,adj],by simp [level,j0]⟩
    | u => exact ⟨.right j0,by simp [graph,adj],by simp [level,j0]⟩
    | short => exact ⟨.x,by simp [graph,adj],by simp [level]⟩
    | left j =>
      by_cases h : j.val=0
      · exact ⟨.tail last,by simp [graph,adj,last,h]; omega,by simp [level,last,h]; omega⟩
      · exact ⟨.x,by simp [graph,adj],by simp [level,h]⟩
    | right j => exact ⟨.left j,by simp [graph,adj],by simp [level]; split <;> omega⟩

theorem walk_from_root (odd : Bool) (hL : 0<L) (hr : 0<r) (y : ThetaVertex L r) :
    WalkLen (graph L r odd) (root hL) y (level odd y) := by
  induction h : level odd y using Nat.strongRecOn generalizing y with
  | ind n ih =>
    by_cases hn : n=0
    · have he := (level_zero odd hL y).mp (h.trans hn)
      subst y
      rw [hn]
      exact WalkLen.nil _
    · obtain ⟨z,had,hz⟩ := predecessor odd hL hr y (by omega)
      have hw := ih (level odd z) (by omega) z rfl
      have hedge : WalkLen (graph L r odd) z y 1 := WalkLen.cons ((graph L r odd).symm had) (WalkLen.nil _)
      have hh := WalkLen.append (graph L r odd) hw hedge
      rw [hz,h] at hh
      exact hh

theorem connected (odd : Bool) (hL : 0<L) (hr : 0<r) : Connected (graph L r odd) := by
  intro a b
  exact ⟨_, WalkLen.append (graph L r odd) (WalkLen.reverse (graph L r odd) (walk_from_root odd hL hr a))
    (walk_from_root odd hL hr b)⟩

theorem walk_level_le (odd : Bool) {a b : ThetaVertex L r} {l : Nat}
    (h : WalkLen (graph L r odd) a b l) : level odd b≤level odd a+l := by
  induction h with
  | nil => omega
  | cons had _ ih =>
    have hh := level_compatible L r odd _ _ had
    omega

theorem dist_from_root (odd : Bool) (hL : 0<L) (hr : 0<r) (hc : Connected (graph L r odd))
    (y : ThetaVertex L r) : dist (graph L r odd) hc (root hL) y=level odd y := by
  have hh := dist_shortest (graph L r odd) hc (root hL) y
  have hlow := walk_level_le odd hh.1
  have hz := (level_zero odd hL (root (r:=r) hL)).mpr rfl
  have hupper := hh.2 _ (walk_from_root odd hL hr y)
  omega

/-- Two distinct neighbours preclude a leaf. -/
theorem not_leaf_two (odd : Bool) (y z w : ThetaVertex L r)
    (hz : (graph L r odd).adj y z) (hw : (graph L r odd).adj y w) (hne : z≠w) :
    ¬IsLeaf (graph L r odd) y := by
  rintro ⟨s,hs,hu⟩
  exact hne ((hu z hz).trans (hu w hw).symm)

/-- The pendant tip is the only leaf. -/
theorem leaf_iff (odd : Bool) (hL : 2≤L) (hr : 0<r) (y : ThetaVertex L r) :
    IsLeaf (graph L r odd) y ↔ y=root (by omega : 0<L) := by
  let j0 : Fin r := ⟨0,hr⟩
  constructor
  · intro h
    cases y with
    | tail i =>
      by_cases hi : i.val=0
      · simp [root,Fin.ext_iff,hi]
      · have hi' := i.isLt
        let j : Fin L := ⟨i.val-1,by omega⟩
        have h1 : (graph L r odd).adj (.tail i) (.tail j) := by simp [graph,adj,j]; omega
        by_cases hh : i.val+1<L
        · let k : Fin L := ⟨i.val+1,hh⟩
          have h2 : (graph L r odd).adj (.tail i) (.tail k) := by simp [graph,adj,k]
          have hne : (ThetaVertex.tail j : ThetaVertex L r)≠.tail k := by simp [Fin.ext_iff,j,k]; omega
          exact False.elim (not_leaf_two odd _ _ _ h1 h2 hne h)
        · cases odd
          · have h2 : (graph L r false).adj (.tail i) .short := by simp [graph,adj]; omega
            exact False.elim (not_leaf_two false _ _ _ h1 h2 (by simp) h)
          · have h2 : (graph L r true).adj (.tail i) (.left j0) := by simp [graph,adj,j0]; omega
            exact False.elim (not_leaf_two true _ _ _ h1 h2 (by simp) h)
    | x => exact False.elim (not_leaf_two odd .x .short (.left j0) (by simp [graph,adj]) (by simp [graph,adj]) (by simp) h)
    | u => exact False.elim (not_leaf_two odd .u .short (.right j0) (by simp [graph,adj]) (by simp [graph,adj]) (by simp) h)
    | short => exact False.elim (not_leaf_two odd .short .x .u (by simp [graph,adj]) (by simp [graph,adj]) (by simp) h)
    | left i => exact False.elim (not_leaf_two odd (.left i) .x (.right i) (by simp [graph,adj]) (by simp [graph,adj]) (by simp) h)
    | right i => exact False.elim (not_leaf_two odd (.right i) .u (.left i) (by simp [graph,adj]) (by simp [graph,adj]) (by simp) h)
  · intro h
    subst y
    let j : Fin L := ⟨1,by omega⟩
    refine ⟨.tail j,by simp [root,graph,adj,j],?_⟩
    intro z hz
    cases z <;> simp [root,graph,adj,j,Fin.ext_iff] at * <;> omega

#print axioms level_zero
#print axioms predecessor
#print axioms walk_from_root
#print axioms connected
#print axioms walk_level_le
#print axioms dist_from_root
#print axioms not_leaf_two
#print axioms leaf_iff
end ThetaVertex
end TotalDomination
