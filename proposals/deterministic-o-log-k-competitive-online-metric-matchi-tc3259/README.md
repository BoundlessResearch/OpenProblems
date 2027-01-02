# Deterministic O(log k)-Competitive Online Metric Matching on the Real Line

## Question

Resolve the open problem **Deterministic O(log k)-Competitive Online Metric Matching on the Real Line** in Online Algorithms — Metric Matching in Doubling Spaces. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch750D4D6.Domain6.TC3259_DetLogKOnlineMetricMatchingLine` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3259` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Syamantak Das, Sharath Raghvendra (2026-12-20), arXiv:2612.32911v1 [cs.DS], Optimal Deterministic Online Matching and Transportation in Doubling Spaces (https://arxiv.org/abs/2612.32911) in Online Algorithms — Metric Matching in Doubling Spaces.

Background from the primary source abstract: In the online metric transportation problem, $n$ servers are distributed among $k$ distinct locations in a metric space. Requests arrive one at a time, and each request must be immediately and irrevocably assigned to an available server, incurring a cost equal to the distance between the request and the server. The objective is to minimize the total assignment cost. We prove that the deterministic Robust Matching (RM) algorithm (Raghvendra, APPROX 2016) achieves a competitive ratio of $O(k^{1-1/d})$ when the metric space has doubling dimension $d$, where $d>1$ is an integer constant. This bound is asymptotically optimal: every deterministic a

Verbatim excerpt from the primary source abstract: "We use this property to construct a hierarchical charging scheme that eliminates the additional $\log^2 n$ factor in the previous analysis of the RM algorithm."

## Sources

- [Optimal Deterministic Online Matching and Transportation in Doubling Spaces (arXiv:2612.32911)](https://arxiv.org/abs/2612.32911)
