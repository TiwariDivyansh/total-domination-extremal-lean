# How to read the proof repository

Start with the PDF's theorem, loss decomposition, and two witness constructions. The complete formal proof can then be navigated as follows. All symbols are in the `TotalDomination` namespace unless noted.

| Mathematical object or proof step | Lean entry point |
|---|---|
| Finite simple undirected graph; no triangles or four-cycles | [Graph.lean](lean/Graph.lean): `Graph`, `TriangleFree`, `FourCycleFree`; finiteness is given by a duplicate-free exhaustive vertex list |
| Connectedness and actual shortest-walk distance | [ShortestPaths.lean](lean/ShortestPaths.lean): `Connected`, `dist`; [GeodesicExistence.lean](lean/GeodesicExistence.lean) |
| Minimum total domination and minimum-degree source set | [GlobalBound.lean](lean/GlobalBound.lean): `MinimumTDS`, `totalDominationNumber`, `minimumDegreeVertices`; [LossProjection.lean](lean/LossProjection.lean): `rootSum` |
| Nonnegative geometric losses | [Arithmetic.lean](lean/Arithmetic.lean), [Coverage.lean](lean/Coverage.lean), [LossProjection.lean](lean/LossProjection.lean), [CoarseBound.lean](lean/CoarseBound.lean) |
| Elimination of low-deficit and distant-leaf configurations | [LeafAveraging.lean](lean/LeafAveraging.lean), [ScreenTheorems.lean](lean/ScreenTheorems.lean), [LargeReduction.lean](lean/LargeReduction.lean), [FiniteReduction.lean](lean/FiniteReduction.lean) |
| Structural case classification | [FullClassification.lean](lean/FullClassification.lean): `classification_full` (composes the zero-, one- and two-selected-extra cases) |
| Exact arithmetic correction | [FiniteSharp.lean](lean/FiniteSharp.lean): `bound8_formula`; [FinalArithmetic.lean](lean/FinalArithmetic.lean): `squareCorrection` |
| Universal inequality for all orders in range | [FullUpper.lean](lean/FullUpper.lean): `SharpOrder`, `sharp_total_domination_upper` |
| Equality witnesses | [WitnessGraph.lean](lean/WitnessGraph.lean), [WitnessDistance.lean](lean/WitnessDistance.lean), [WitnessLists.lean](lean/WitnessLists.lean), [WitnessSums.lean](lean/WitnessSums.lean), [WitnessEquality.lean](lean/WitnessEquality.lean); `ThetaVertex.minimum_degree_singleton` proves the unique minimum-degree vertex |
| Combined inequality and equality | [SharpTheorem.lean](lean/SharpTheorem.lean): `graphLoss8`, `SharpAttainment`, `sharp_attainment`, `sharp_extremal_theorem` |

## Why the Lean formula looks different

Let n be the vertex count, A the minimum-degree vertex set, q=|A|, Q the sum of shortest distances over all ordered pairs (a,v) with a in A and v a vertex, and t the actual minimum total domination number. Thus b=Q/[q(n-1)]. Lean scales the gap loss to avoid rational division:

    graphLoss8 = q*((n-2)^2 + 8*(n-1)*t) - 8*Q.

Divide by the positive number 8q(n-1). The result is exactly U(n)-(b-t). The theorem proves graphLoss8 >= q*bound8(n), and an explicit graph attains equality for every allowed n. The arithmetic theorem evaluates bound8(n) as

    even:  8*(n-1) +  8 + 4*rho^2
    odd:  10*(n-1) + 17 + 4*rho^2.

Dividing by 8(n-1) recovers the two corrections in the manuscript, so the two formulations express the same extremal value. The integer-scaled theorem references the actual minimum, not just an arbitrary feasible dominating set.

## What was verified in this snapshot

All 48 Lean source files and the original test scripts are byte-for-byte identical to the previously verified v7 research packet. A fresh build of those exact Lean sources and log audit passed on 27 December 2026; the new exposition, diagrams, and documentation do not modify the core formal proof. Numerical test outputs are retained from the prior runs. The complete upper bound and attainment are formalized, but an external human review is still outstanding.
