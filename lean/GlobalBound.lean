import CoarseBound

namespace TotalDomination
universe u
variable {V : Type u} (G : Graph V)

/-- The root inequality summed over an arbitrary source list. For a nonempty
list, dividing the integer inequality by 8|A|(n-1) precisely yields a bound
on the mean of all root-to-other-vertex distances. -/
theorem coarse_source_average_gap (hc : Connected G) (vertices : List V)
    (hv : vertices.Nodup) (hall : ∀ v : V, v ∈ vertices)
    (hn : 2 ≤ vertices.length) (A S : List V)
    (ht : TriangleFree G) (hq : FourCycleFree G)
    (hs : TotalDominates G S) :
    8*((A.map (fun a => (vertices.map (dist G hc a)).sum)).sum : Int) ≤
      (A.length : Int)*(((vertices.length : Int)-2)*((vertices.length : Int)-2) +
      8*((vertices.length : Int)-1)*(S.length : Int)) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have h := coarse_root_gap G hc vertices hv hall hn a S ht hq hs
    simp only [List.map_cons,List.sum_cons,Int.ofNat_add,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega

theorem exists_other_vertex (vertices : List V)
    (hv : vertices.Nodup) (hn : 2 ≤ vertices.length) (a : V) :
    ∃ b : V, b ≠ a := by
  classical
  cases vertices with
  | nil => simp at hn
  | cons x xs =>
    cases xs with
    | nil => simp at hn
    | cons y ys =>
      have hxy : x ≠ y := by
        intro he
        subst y
        exact (List.nodup_cons.mp hv).1 (by simp)
      by_cases h : x = a
      · exact ⟨y,fun he => hxy (h.trans he.symm)⟩
      · exact ⟨x,h⟩

theorem connected_nontrivial_has_neighbor (hc : Connected G)
    (vertices : List V) (hv : vertices.Nodup)
    (hn : 2 ≤ vertices.length) (a : V) :
    ∃ b : V, G.adj a b := by
  obtain ⟨b,hb⟩ := exists_other_vertex vertices hv hn a
  obtain ⟨l,hw⟩ := hc a b
  cases hw with
  | nil => exact False.elim (hb rfl)
  | cons h _ => exact ⟨_,h⟩

theorem all_vertices_dominate (hc : Connected G) (vertices : List V)
    (hv : vertices.Nodup) (hall : ∀ v : V, v ∈ vertices)
    (hn : 2 ≤ vertices.length) : TotalDominates G vertices := by
  intro v
  obtain ⟨x,hx⟩ := connected_nontrivial_has_neighbor G hc vertices hv hn v
  exact ⟨x,hall x,hx⟩

def MinimumTDS (S : List V) : Prop :=
  S.Nodup ∧ TotalDominates G S ∧
    ∀ T : List V, T.Nodup → TotalDominates G T → S.length ≤ T.length

theorem minimum_tds_of_candidate (m : Nat)
    (h : ∃ S : List V, S.Nodup ∧ TotalDominates G S ∧ S.length=m) :
    ∃ S : List V, MinimumTDS G S := by
  classical
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hh : ∃ k < m, ∃ S : List V, S.Nodup ∧ TotalDominates G S ∧ S.length=k
    · obtain ⟨k,hk,hS⟩ := hh
      exact ih k hk hS
    · obtain ⟨S,hnd,hd,hl⟩ := h
      refine ⟨S,hnd,hd,?_⟩
      intro T htn htd
      by_cases hsmall : T.length < m
      · exact False.elim (hh ⟨T.length,hsmall,T,htn,htd,rfl⟩)
      · omega

theorem minimum_tds_exists (hc : Connected G) (vertices : List V)
    (hv : vertices.Nodup) (hall : ∀ v : V, v ∈ vertices)
    (hn : 2 ≤ vertices.length) : ∃ S : List V, MinimumTDS G S :=
  minimum_tds_of_candidate G vertices.length
    ⟨vertices,hv,all_vertices_dominate G hc vertices hv hall hn,rfl⟩

noncomputable def totalDominationNumber (hc : Connected G) (vertices : List V)
    (hv : vertices.Nodup) (hall : ∀ v : V, v ∈ vertices)
    (hn : 2 ≤ vertices.length) : Nat :=
  (Classical.choose (minimum_tds_exists G hc vertices hv hall hn)).length

theorem totalDominationNumber_spec (hc : Connected G) (vertices : List V)
    (hv : vertices.Nodup) (hall : ∀ v : V, v ∈ vertices)
    (hn : 2 ≤ vertices.length) :
    ∃ S : List V, MinimumTDS G S ∧
      S.length = totalDominationNumber G hc vertices hv hall hn :=
  ⟨Classical.choose (minimum_tds_exists G hc vertices hv hall hn),
    Classical.choose_spec (minimum_tds_exists G hc vertices hv hall hn),rfl⟩

noncomputable def degree (vertices : List V) (a : V) : Nat :=
  vertices.countP (edgeBool G a)

noncomputable def minimumDegreeVertices (vertices : List V) : List V := by
  classical
  exact vertices.filter (fun a => decide (∀ b : V, degree G vertices a ≤ degree G vertices b))

theorem minimum_degree_vertices_nonempty (vertices : List V)
    (hall : ∀ v : V, v ∈ vertices) (hn : 2 ≤ vertices.length) :
    minimumDegreeVertices G vertices ≠ [] := by
  classical
  have hne : vertices ≠ [] := by
    intro h
    rw [h] at hn
    simp at hn
  obtain ⟨a,ha,hm⟩ := list_max_exists vertices
    (fun v => vertices.length - degree G vertices v) hne
  have hm' : ∀ v : V, degree G vertices a ≤ degree G vertices v := by
    intro v
    have hav := hm v (hall v)
    have ha' : degree G vertices a ≤ vertices.length := List.countP_le_length
    have hv' : degree G vertices v ≤ vertices.length := List.countP_le_length
    omega
  have hmem : a ∈ minimumDegreeVertices G vertices := by
    unfold minimumDegreeVertices
    exact List.mem_filter.mpr ⟨ha,decide_eq_true hm'⟩
  intro h
  rw [h] at hmem
  simp at hmem

/-- The manuscript's preliminary bound b(G)-gamma_t(G) ≤ U_n, expressed
without division over actual finite connected simple graphs with no triangle
or four-cycle. The minimum-degree source list is defined rather than assumed.
This is a full graph theorem, but is weaker than the manuscript's sharp bound. -/
theorem coarse_minimum_degree_gap (hc : Connected G) (vertices : List V)
    (hv : vertices.Nodup) (hall : ∀ v : V, v ∈ vertices)
    (hn : 2 ≤ vertices.length) (ht : TriangleFree G) (hq : FourCycleFree G) :
    let A := minimumDegreeVertices G vertices
    let t := totalDominationNumber G hc vertices hv hall hn
    8*((A.map (fun a => (vertices.map (dist G hc a)).sum)).sum : Int) ≤
      (A.length : Int)*(((vertices.length : Int)-2)*((vertices.length : Int)-2) +
      8*((vertices.length : Int)-1)*(t : Int)) := by
  obtain ⟨S,hS,hl⟩ := totalDominationNumber_spec G hc vertices hv hall hn
  have h := coarse_source_average_gap G hc vertices hv hall hn
    (minimumDegreeVertices G vertices) S ht hq hS.2.1
  rw [hl] at h
  exact h

#print axioms coarse_source_average_gap
#print axioms exists_other_vertex
#print axioms connected_nontrivial_has_neighbor
#print axioms all_vertices_dominate
#print axioms minimum_tds_of_candidate
#print axioms minimum_tds_exists
#print axioms totalDominationNumber_spec
#print axioms minimum_degree_vertices_nonempty
#print axioms coarse_minimum_degree_gap
end TotalDomination
