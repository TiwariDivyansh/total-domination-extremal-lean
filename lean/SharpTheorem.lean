import WitnessEquality
namespace TotalDomination

universe u

/-- The numerator of the loss from U_n, scaled by 8|A|(n-1).
The mean distance is over precisely the minimum-degree vertices A. -/
noncomputable def graphLoss8 {V : Type u} (G : Graph V) (hc : Connected G)
    (vertices : List V) (t : Nat) : Int :=
  let A := minimumDegreeVertices G vertices
  (A.length : Int)*(((vertices.length : Int)-2)*((vertices.length : Int)-2)+8*((vertices.length : Int)-1)*(t : Int))-
  8*((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int)

def HasFiveCycle {V : Type u} (G : Graph V) : Prop :=
  ∃ a b c d e : V, ([a,b,c,d,e] : List V).Nodup ∧
    G.adj a b ∧ G.adj b c ∧ G.adj c d ∧ G.adj d e ∧ G.adj e a

/-- An explicit integer version of the universal upper bound on b(G)-td(G). -/
theorem graph_loss_lower {V : Type u} (G : Graph V) (hc : Connected G)
    (vertices : List V) (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices)
    (hn : SharpOrder vertices.length) (hn2 : 2≤vertices.length)
    (ht : TriangleFree G) (hq : FourCycleFree G) :
    graphLoss8 G hc vertices (totalDominationNumber G hc vertices hv hall hn2) ≥
      ((minimumDegreeVertices G vertices).length : Int)*bound8 vertices.length :=
  sharp_total_domination_upper vertices hv hall hn hn2 ht hq

namespace ThetaVertex
variable {L r : Nat}

/-- The universal sharp upper bound and an exact equality candidate also
certify that the displayed dominating set has minimum cardinality. -/
theorem candidate_attains (N : Nat) (hn : SharpOrder N)
    (odd : Bool) (hL : 2≤L) (hr : 0<r) (hmod : if odd then L%4=0 else L%4=1)
    (hN : (vertices L r).length=N) (hc : Connected (graph L r odd))
    (hn2 : 2≤(vertices L r).length)
    (hLoss : ((N : Int)-2)*((N : Int)-2)+8*((N : Int)-1)*((tds L r).length : Int)-
      8*(rootSum (G:=graph L r odd) (hc:=hc) (vertices L r) (root (by omega : 0<L)) : Int)=bound8 N) :
    let t := totalDominationNumber (graph L r odd) hc (vertices L r) (vertices_nodup L r) (vertices_all L r) hn2
    t=(tds L r).length ∧
      graphLoss8 (graph L r odd) hc (vertices L r) t =
      ((minimumDegreeVertices (graph L r odd) (vertices L r)).length : Int)*bound8 N := by
  dsimp
  let t := totalDominationNumber (graph L r odd) hc (vertices L r) (vertices_nodup L r) (vertices_all L r) hn2
  let T := (tds L r).length
  let n : Int := N
  let a : ThetaVertex L r := root (by omega : 0<L)
  let Q : Int := rootSum (G:=graph L r odd) (hc:=hc) (vertices L r) a
  have hA := minimum_degree_singleton odd hL hr hc
  change minimumDegreeVertices (graph L r odd) (vertices L r)=[a] at hA
  have hOrder : SharpOrder (vertices L r).length := by rw [hN]; exact hn
  have hupper := graph_loss_lower (graph L r odd) hc (vertices L r) (vertices_nodup L r) (vertices_all L r) hOrder hn2
    (triangle_free L r odd) (four_cycle_free L r odd)
  unfold graphLoss8 at hupper
  dsimp only at hupper
  rw [hA,hN] at hupper
  simp only [List.length_cons,List.length_nil,Nat.zero_add,List.map_singleton,List.sum_cons,List.sum_nil,Nat.add_zero] at hupper
  change (1 : Int)*((n-2)*(n-2)+8*(n-1)*(t : Int))-8*Q≥1*bound8 N at hupper
  obtain ⟨S,hS,he⟩ := totalDominationNumber_spec (graph L r odd) hc (vertices L r) (vertices_nodup L r) (vertices_all L r) hn2
  have hdom := tds_dominates (r:=r) odd hL hmod
  have ht : t≤T := by simpa [t,T,←he] using hS.2.2 (tds L r) (tds_nodup L r) hdom
  change (n-2)*(n-2)+8*(n-1)*(T : Int)-8*Q=bound8 N at hLoss
  have hteq : t=T := by
    by_cases h : t=T
    · exact h
    · have hlt : (t : Int)<(T : Int) := by omega
      have hmul := Int.mul_lt_mul_of_pos_left hlt (show 0<8*(n-1) by omega)
      omega
  refine ⟨hteq,?_⟩
  unfold graphLoss8
  dsimp only
  rw [hA,hN]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,List.map_singleton,List.sum_cons,List.sum_nil,Nat.add_zero]
  change (1 : Int)*((n-2)*(n-2)+8*(n-1)*(t : Int))-8*Q=1*bound8 N
  rw [hteq]
  omega

end ThetaVertex

/-- A finite graph of exactly order N, of girth five, that attains the
scaled sharp loss with its actual minimum total dominating cardinality. -/
def SharpAttainment (N : Nat) : Prop :=
  ∃ (V : Type) (G : Graph V) (hc : Connected G) (vertices : List V)
    (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices) (hn2 : 2≤vertices.length),
    vertices.length=N ∧ TriangleFree G ∧ FourCycleFree G ∧ HasFiveCycle G ∧
    graphLoss8 G hc vertices (totalDominationNumber G hc vertices hv hall hn2) =
      ((minimumDegreeVertices G vertices).length : Int)*bound8 N

/-- Exact attainment at every claimed order. The two families are the
pendant theta graphs with the attachment on the short or long arm. -/
theorem sharp_attainment (N : Nat) (hn : SharpOrder N) : SharpAttainment N := by
  classical
  have hn42 : 42≤N := by rcases hn with h|h <;> omega
  obtain ⟨he7,hemod,hm,horder⟩ := witness_parameters N hn42
  by_cases hp : N%2=0
  · let L := witnessE N-2
    let r := witnessM N+1
    have hL : 2≤L := by omega
    have hr : 0<r := by omega
    have hmod : L%4=1 := by omega
    have he : witnessE N=L+2 := by omega
    simp only [hp,if_true] at horder
    have hN : N=L+3+2*r := by omega
    let V := ThetaVertex L r
    let G := ThetaVertex.graph L r false
    let hc := ThetaVertex.connected false (by omega : 0<L) hr
    let vs := ThetaVertex.vertices L r
    have hnV : vs.length=N := by rw [ThetaVertex.vertices_length]; omega
    have hn2 : 2≤vs.length := by omega
    have hLoss := ThetaVertex.even_witness_loss N hn42 hp hN he hL hr hc
    obtain ⟨hmin,heq⟩ := ThetaVertex.candidate_attains N hn false hL hr hmod hnV hc hn2 hLoss
    exact ⟨V,G,hc,vs,ThetaVertex.vertices_nodup L r,ThetaVertex.vertices_all L r,hn2,hnV,
      ThetaVertex.triangle_free L r false,ThetaVertex.four_cycle_free L r false,ThetaVertex.five_cycle L r false hr,heq⟩
  · let L := witnessE N-3
    let r := witnessM N+2
    have hL : 2≤L := by omega
    have hr : 0<r := by omega
    have hmod : L%4=0 := by omega
    have he : witnessE N=L+3 := by omega
    simp only [hp,if_false] at horder
    have hN : N=L+3+2*r := by omega
    let V := ThetaVertex L r
    let G := ThetaVertex.graph L r true
    let hc := ThetaVertex.connected true (by omega : 0<L) hr
    let vs := ThetaVertex.vertices L r
    have hnV : vs.length=N := by rw [ThetaVertex.vertices_length]; omega
    have hn2 : 2≤vs.length := by omega
    have hLoss := ThetaVertex.odd_witness_loss N hn42 (by omega) hN he hL hr hc
    obtain ⟨hmin,heq⟩ := ThetaVertex.candidate_attains N hn true hL hr hmod hnV hc hn2 hLoss
    exact ⟨V,G,hc,vs,ThetaVertex.vertices_nodup L r,ThetaVertex.vertices_all L r,hn2,hnV,
      ThetaVertex.triangle_free L r true,ThetaVertex.four_cycle_free L r true,ThetaVertex.five_cycle L r true hr,heq⟩

/-- The complete exact extremal theorem: universal lower bound on scaled
loss (upper bound on the gap), and a girth-five finite graph attaining it.
Because |A| and n-1 are positive, this is equivalent to the rational formula
M_5(n)=U_n-bound8(n)/(8(n-1)). -/
theorem sharp_extremal_theorem (N : Nat) (hn : SharpOrder N) :
    (∀ (V : Type u) (G : Graph V) (hc : Connected G) (vertices : List V)
      (hv : vertices.Nodup) (hall : ∀ v : V, v∈vertices) (hn2 : 2≤vertices.length),
      vertices.length=N → TriangleFree G → FourCycleFree G →
      graphLoss8 G hc vertices (totalDominationNumber G hc vertices hv hall hn2) ≥
        ((minimumDegreeVertices G vertices).length : Int)*bound8 N) ∧ SharpAttainment N := by
  refine ⟨?_,sharp_attainment N hn⟩
  intro V G hc vertices hv hall hn2 hN ht hq
  have ho : SharpOrder vertices.length := by rw [hN]; exact hn
  have h := graph_loss_lower G hc vertices hv hall ho hn2 ht hq
  rw [hN] at h
  exact h

#print axioms graph_loss_lower
#print axioms ThetaVertex.candidate_attains
#print axioms sharp_attainment
#print axioms sharp_extremal_theorem
end TotalDomination
