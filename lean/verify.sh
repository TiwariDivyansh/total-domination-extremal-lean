#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
BUILD="$(mktemp -d)"
trap 'rm -rf "$BUILD"' EXIT
export LEAN_PATH="$BUILD"
"$LEAN" --version
for f in Arithmetic Coverage Graph Projection ThresholdArithmetic FiniteThreshold ShortestPaths Incidence GeodesicExistence CoarseBound GlobalBound FinalArithmetic SlackGeometry Tiling HalfSlack LossProjection LeafAveraging ScreenBridge ScreenTheorems FiniteBridge FiniteReduction FiniteSharp Matching AllPathClassification WitnessArithmetic ConfigTools OneExtraConfig SupportMatching OneExtraHigh ReservedPairing OneExtraLow TwoExtraConfig TwoExtraGeometry TwoExtraLow TwoExtraEndLow TwoExtraHigh FullClassification FiniteComplete LargeArithmetic LargeScreen LargeReduction FullUpper WitnessGraph WitnessDistance WitnessLists WitnessSums WitnessEquality SharpTheorem; do
  printf '\n=== %s ===\n' "$f"
  "$LEAN" -o "$BUILD/$f.olean" "$f.lean"
done
