# Deterministic Worst-Case Polylogarithmic Update Time for Fully Dynamic Exact Global Minimum Cut in General Unweighted Graphs

## Question

Resolve the open problem **Deterministic Worst-Case Polylogarithmic Update Time for Fully Dynamic Exact Global Minimum Cut in General Unweighted Graphs** in Dynamic Graph Algorithms — Fully Dynamic Exact Minimum Cut. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch749D4D6.Domain6.TC3253_DetPolylogFullyDynamicExactMinCut` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3253` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Antoine El-Hayek, Monika Henzinger, David Rasmussen Lolck, Da Wei Zheng (2026-12-22), arXiv:2612.37916v1 [cs.DS], Fully Dynamic Exact Minimum Cut in Graphs with Low Edge Connectivity (https://arxiv.org/abs/2612.37916) in Dynamic Graph Algorithms — Fully Dynamic Exact Minimum Cut.

Background from the primary source abstract: We present a randomized algorithm for maintaining an exact global minimum cut in a fully dynamic unweighted undirected graph on $n$ vertices. Our algorithm achieves $n^{o(1)}$ amortized update time whenever the minimum cut value remains subpolynomial in $n$. More generally, if the current minimum cut value is at most $n^\varepsilon$ for any $\varepsilon>0$, the amortized update time for an update is $n^{O(\sqrt{\varepsilon})}$. The algorithm returns the minimum cut value in constant time and reports the edges of a minimum cut in time linear in its size. This extends the range of minimum cut values admitting subpolynomial update time beyond the $2^{\Theta(\log^{3/4-\varepsilon}n)}$ threshold achieved by the deterministic algorithm of El-Hayek, Henzinger, and Li (SODA 2026) for any fixed $\varepsilon>0$.

Verbatim excerpt from the primary source abstract: "This extends the range of minimum cut values admitting subpolynomial update time beyond the $2^{\Theta(\log^{3/4-\varepsilon}n)}$ threshold achieved by the deterministic algorithm of El-Hayek, Henzinger, and Li (SODA 2026) for any fixed $\varepsilon>0$."

## Sources

- [Fully Dynamic Exact Minimum Cut in Graphs with Low Edge Connectivity (arXiv:2612.37916)](https://arxiv.org/abs/2612.37916)
