# Deterministic Near-Linear-Time Exact Minimum-Cost Flow on Integral Capacitated Directed Networks

## Question

Resolve the open problem **Deterministic Near-Linear-Time Exact Minimum-Cost Flow on Integral Capacitated Directed Networks** in Graph Optimization and Near-Linear Network Flows. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch748D4D6.Domain6.TC3250_DeterministicNearLinearMinCostFlow` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3250` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Alex Wice (2026-12-25), arXiv:2612.21496v2 [cs.DS], Maximum Flow and Minimum-Cost Flow in Near-Linear Time (https://arxiv.org/abs/2612.21496) in Graph Optimization and Near-Linear Network Flows.

Background from the primary source abstract: We give randomized algorithms for exact maximum flow and minimum-cost flow in directed graphs with n vertices and m arcs. Both run in O((m+n) log^O(1) (n+W)) expected time for integral capacities, costs and demands of magnitude at most W. We use the cuts of a static congestion approximator as coordinates for convex optimization over vertex potentials. To bound the accumulated variance of our gradient estimates, we apply linear coupling to the sum of the objective and the error in its tangent approximation.

Verbatim excerpt from the primary source abstract: "To bound the accumulated variance of our gradient estimates, we apply linear coupling to the sum of the objective and the error in its tangent approximation."

## Sources

- [Maximum Flow and Minimum-Cost Flow in Near-Linear Time (arXiv:2612.21496)](https://arxiv.org/abs/2612.21496)
