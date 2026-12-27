import FullClassification
import FiniteSharp
namespace TotalDomination
universe u
variable {V : Type u} {G : Graph V} {hc : Connected G}

/-- Sharp upper bound for the finite interval, without any unproved structural
hypothesis. The graph is arbitrary within the stated assumptions. -/
theorem finite_sharp_average (vertices : List V) (hv : vertices.Nodup)
    (hall : ∀ v : V, v∈vertices) (hn : FiniteOrder vertices.length)
    (S : List V) (ht : TriangleFree G) (hq : FourCycleFree G) (hs : TotalDominates G S) :
    let A := minimumDegreeVertices G vertices
    (A.length : Int)*(((vertices.length : Int)-2)*((vertices.length : Int)-2)+8*((vertices.length : Int)-1)*(S.length : Int))-
    8*((A.map (rootSum (G:=G) (hc:=hc) vertices)).sum : Int) ≥ (A.length : Int)*bound8 vertices.length := by
  apply finite_sharp_average_conditional vertices hv hall hn S ht hq hs
  intro a P he hsl hleaf
  exact classification_full P vertices hv hall S ht hq hs hsl he hleaf

#print axioms finite_sharp_average
end TotalDomination
