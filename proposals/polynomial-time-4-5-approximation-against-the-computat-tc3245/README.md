# Polynomial-Time 4/5-Approximation Against the Computationally Unbounded Online Optimum for Known i.i.d. Unweighted Bipartite Matching

## Question

Resolve the open problem **Polynomial-Time 4/5-Approximation Against the Computationally Unbounded Online Optimum for Known i.i.d. Unweighted Bipartite Matching** in Online Algorithms and Stochastic Matching Complexity. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch747D4D6.Domain6.TC3245_IIDOnlineMatchingOptimalApproxThreshold` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3245` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Yifeng Teng, Zongjun Yang (2026-11-17), arXiv:2611.23157v1 [cs.DS; cs.CC; cs.GT], Computational Hardness of Online Stochastic Matching (https://arxiv.org/abs/2611.23157) in Online Algorithms and Stochastic Matching Complexity.

Background from the primary source abstract: In the online stochastic matching problem on a bipartite graph, offline vertices are given in advance, and online requests arrive sequentially from known distributions, each matched immediately and irrevocably to a free neighbor or rejected. Computational hardness results of the optimal online strategy have been known only for instances where online vertices have a fixed arrival order [Papadimitriou et al., 2024]. For random-order arrivals or even i.i.d. arrivals, it has been long open since the problem was proposed [Feldman et al., 2009]. In this paper, we give the first computational hardness results for online stochastic matching with random-order arrivals. In particular, we prove that for known i.i.d. arrivals, computing the online optimum is APX-hard, ruling out a Polynomial-Time Approximation Scheme unless P = NP, even in unweighted graphs with two offline neighbors per online vertex. For random-order arrivals, even when there is only one offline node (i.e., the prophet secretary setting), computing the optimal online policy is #P-hard, resolving an open problem since [Dütting et al., 2023].

Verbatim excerpt from the primary source abstract: "For random-order arrivals, even when there is only one offline node (i.e., the prophet secretary setting), computing the optimal online policy is #P-hard, resolving an open problem since [Dütting et al., 2023]."

## Sources

- [Computational Hardness of Online Stochastic Matching (arXiv:2611.23157)](https://arxiv.org/abs/2611.23157)
