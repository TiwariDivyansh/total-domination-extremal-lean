import GlobalBound
import Projection
namespace TotalDomination
universe u
variable {V : Type u} (G : Graph V)

/-- An indexed eccentric geodesic with actual graph distances. -/
structure EccGeo (hc : Connected G) (a : V) where
  e : Nat
  p : Nat → V
  level : ∀ i, i ≤ e → dist G hc a (p i) = i
  edge : ∀ i, i < e → G.adj (p i) (p (i+1))
  maximal : ∀ v, dist G hc a v ≤ e

variable {G} {hc : Connected G} {a : V} (P : EccGeo G hc a)

def OnPath (v : V) : Prop := ∃ i ≤ P.e, v = P.p i

theorem index_injective {i j : Nat} (hi : i ≤ P.e) (hj : j ≤ P.e)
    (h : P.p i = P.p j) : i=j := by
  have h' := congrArg (dist G hc a) h
  rw [P.level i hi,P.level j hj] at h'
  exact h'

theorem path_edge_iff {i j : Nat} (hi : i ≤ P.e) (hj : j ≤ P.e) :
    G.adj (P.p i) (P.p j) ↔ (i+1=j ∨ j+1=i) := by
  constructor
  · intro h
    have hl := shortest_levels_compatible G hc a _ _ h
    rw [P.level i hi,P.level j hj] at hl
    have hn : i ≠ j := by
      intro he
      subst j
      exact G.loopless _ h
    omega
  · intro h
    rcases h with h | h
    · rw [← h]
      exact P.edge i (by omega)
    · rw [← h]
      exact G.symm (P.edge j (by omega))

theorem outside_row_le_one (ht : TriangleFree G) (hq : FourCycleFree G)
    (x : V) (hx : ¬ OnPath P x) : rowCount G P.p P.e x ≤ 1 :=
  extra_row_le_one G hc a P.p P.e ht hq P.level P.edge x
    (fun i hi he => hx ⟨i,hi,he⟩)

theorem endpoint_row_le_one (h : 0 < P.e) :
    rowCount G P.p P.e (P.p 0) ≤ 1 ∧
    rowCount G P.p P.e (P.p P.e) ≤ 1 := by
  constructor <;> unfold rowCount
  · apply countP_unique_le_one _ _ List.nodup_range
    intro i hi j hj hai haj
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have h1 := (path_edge_iff P (i:=0) (j:=i) (by omega) (by omega)).mp ((edgeBool_true G _ _).mp hai)
    have h2 := (path_edge_iff P (i:=0) (j:=j) (by omega) (by omega)).mp ((edgeBool_true G _ _).mp haj)
    omega
  · apply countP_unique_le_one _ _ List.nodup_range
    intro i hi j hj hai haj
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have h1 := (path_edge_iff P (i:=P.e) (j:=i) (by omega) (by omega)).mp ((edgeBool_true G _ _).mp hai)
    have h2 := (path_edge_iff P (i:=P.e) (j:=j) (by omega) (by omega)).mp ((edgeBool_true G _ _).mp haj)
    omega

theorem sum_mem_le {A : Type u} (xs : List A) (f : A → Nat) (x : A) (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have hh := ih h
      omega

theorem two_mem_sum_le {A : Type u} (xs : List A) (f : A → Nat) (x y : A)
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    f x+f y ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with h | hx
    · subst z
      rcases List.mem_cons.mp hy with h | hy
      · exact False.elim (hne h.symm)
      · have hh := sum_mem_le zs f y hy
        omega
    · rcases List.mem_cons.mp hy with h | hy
      · subst z
        have hh := sum_mem_le zs f x (List.mem_cons.mp hx |>.resolve_left hne)
        omega
      · have hh := ih hx hy
        omega

noncomputable def unused (S : List V) : Nat :=
    (S.map (fun x => 2-rowCount G P.p P.e x)).sum
noncomputable def repeated (S : List V) : Nat :=
    ((List.range (P.e+1)).map (fun j => colCount G P.p S j - 1)).sum

theorem slack_eq (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) :
    2*S.length = P.e+1 + unused P S + repeated P S := by
  have h := true_geodesic_coverage_deficit G hc a P.p P.e S ht hq P.level P.edge hs
  simpa [unused,repeated,List.map_map,Function.comp_def] using h

theorem unused_ge (S : List V) (x : V) (hx : x ∈ S) :
    2-rowCount G P.p P.e x ≤ unused P S :=
  sum_mem_le S (fun v => 2-rowCount G P.p P.e v) x hx

theorem unused_ge_two (S : List V) (x y : V) (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) :
    (2-rowCount G P.p P.e x)+(2-rowCount G P.p P.e y) ≤ unused P S :=
  two_mem_sum_le S (fun v => 2-rowCount G P.p P.e v) x y hx hy hne

theorem repeat_ge (S : List V) (j : Nat) (hj : j ≤ P.e) :
    colCount G P.p S j - 1 ≤ repeated P S :=
  sum_mem_le (List.range (P.e+1)) (fun j => colCount G P.p S j - 1) j (List.mem_range.mpr (by omega))

theorem two_adj_selected_col (S : List V) (j : Nat) (x y : V)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hax : G.adj (P.p j) x) (hay : G.adj (P.p j) y) :
    2 ≤ colCount G P.p S j := by
  have h := two_mem_sum_le S (fun v => if edgeBool G v (P.p j) then 1 else 0) x y hx hy hne
  rw [sum_indicator] at h
  have h1 := (edgeBool_true G x (P.p j)).mpr (G.symm hax)
  have h2 := (edgeBool_true G y (P.p j)).mpr (G.symm hay)
  unfold colCount
  simpa [h1,h2] using h

theorem row_positive_has_path_neighbor (x : V) (h : 0 < rowCount G P.p P.e x) :
    ∃ i ≤ P.e, G.adj x (P.p i) := by
  unfold rowCount at h
  obtain ⟨i,hi,he⟩ := List.countP_pos_iff.mp h
  exact ⟨i,by have h' := List.mem_range.mp hi; omega,(edgeBool_true G _ _).mp he⟩

/-- With at most two units of coverage deficit, every selected vertex is
on the geodesic or adjacent to it. A selected extra with no path neighbor
would require another selected extra and consume at least three units. -/
theorem small_slack_selected_near (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length ≤ P.e+3)
    (x : V) (hx : x ∈ S) :
    OnPath P x ∨ ∃ i ≤ P.e, G.adj x (P.p i) := by
  have h := slack_eq P S ht hq hs
  by_cases hp : OnPath P x
  · exact Or.inl hp
  · right
    by_cases hr : 0 < rowCount G P.p P.e x
    · exact row_positive_has_path_neighbor P x hr
    · obtain ⟨y,hy,ha⟩ := hs x
      have hne : x ≠ y := by
        intro he
        subst y
        exact G.loopless _ ha
      by_cases hpy : OnPath P y
      · obtain ⟨i,hi,rfl⟩ := hpy
        exact ⟨i,hi,ha⟩
      · have hyrow := outside_row_le_one P ht hq y hpy
        have hsum := unused_ge_two P S x y hx hy hne
        omega

theorem small_slack_all_near (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hsl : 2*S.length ≤ P.e+3) (x : V) :
    ∃ i ≤ P.e, dist G hc x (P.p i) ≤ 2 := by
  obtain ⟨y,hy,ha⟩ := hs x
  rcases small_slack_selected_near P S ht hq hs hsl y hy with h | h
  · obtain ⟨i,hi,rfl⟩ := h
    exact ⟨i,hi,by rw [edge_dist_one G hc ha]; omega⟩
  · obtain ⟨i,hi,hyi⟩ := h
    refine ⟨i,hi,?_⟩
    have hh := dist_triangle G hc x y (P.p i)
    rw [edge_dist_one G hc ha,edge_dist_one G hc hyi] at hh
    omega

theorem zero_slack_selected_path (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1) (x : V) (hx : x ∈ S) :
    OnPath P x := by
  classical
  by_cases hp : OnPath P x
  · exact hp
  · have h := slack_eq P S ht hq hs
    have hu := unused_ge P S x hx
    have hr := outside_row_le_one P ht hq x hp
    omega

theorem zero_slack_endpoints_unselected (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1) (he : 0 < P.e) :
    P.p 0 ∉ S ∧ P.p P.e ∉ S := by
  have h := slack_eq P S ht hq hs
  have hr := endpoint_row_le_one P he
  constructor <;> intro hm
  · have hu := unused_ge P S (P.p 0) hm
    omega
  · have hu := unused_ge P S (P.p P.e) hm
    omega

theorem zero_slack_all_near (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1) (x : V) :
    ∃ i ≤ P.e, dist G hc x (P.p i) ≤ 1 := by
  obtain ⟨y,hy,ha⟩ := hs x
  obtain ⟨i,hi,rfl⟩ := zero_slack_selected_path P S ht hq hs hz y hy
  exact ⟨i,hi,by simp [edge_dist_one G hc ha]⟩

/-- A leaf is a vertex with exactly one neighbor. -/
def IsLeaf (G : Graph V) (x : V) : Prop :=
  ∃ y, G.adj x y ∧ ∀ z, G.adj x z → z=y

/-- In the zero-deficit case the terminal path vertex must be a leaf.
This is now a graph-level proof, not a finite check. -/
theorem zero_slack_terminal_leaf (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) (hz : 2*S.length = P.e+1) (he : 0 < P.e) :
    IsLeaf G (P.p P.e) := by
  have hnot := (zero_slack_endpoints_unselected P S ht hq hs hz he).2
  refine ⟨P.p (P.e-1), ?_,?_⟩
  · have h := P.edge (P.e-1) (by omega)
    have h' : P.e-1+1=P.e := by omega
    rw [h'] at h
    exact G.symm h
  · intro z haz
    by_cases hp : OnPath P z
    · obtain ⟨i,hi,rfl⟩ := hp
      have h := (path_edge_iff P (i:=P.e) (j:=i) (by omega) hi).mp haz
      have hi' : i=P.e-1 := by omega
      rw [hi']
    · obtain ⟨y,hy,hzy⟩ := hs z
      obtain ⟨i,hi,rfl⟩ := zero_slack_selected_path P S ht hq hs hz y hy
      have hh := true_geodesic_extra_unique G hc a P.p P.e z ht hq P.level P.edge
        (fun i hi h => hp ⟨i,hi,h⟩) i P.e hi (by omega) hzy (G.symm haz)
      subst i
      exact False.elim (hnot hy)

#print axioms index_injective
#print axioms path_edge_iff
#print axioms outside_row_le_one
#print axioms endpoint_row_le_one
#print axioms sum_mem_le
#print axioms two_mem_sum_le
#print axioms slack_eq
#print axioms unused_ge
#print axioms unused_ge_two
#print axioms repeat_ge
#print axioms two_adj_selected_col
#print axioms row_positive_has_path_neighbor
#print axioms small_slack_selected_near
#print axioms small_slack_all_near
#print axioms zero_slack_selected_path
#print axioms zero_slack_endpoints_unselected
#print axioms zero_slack_all_near
#print axioms zero_slack_terminal_leaf
end TotalDomination
