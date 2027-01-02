# Uniform Positive Lower Bound on the Maximum Cycle Crossing Ratio in One-Sided Crossing Minimization

## Question

Resolve the open problem **Uniform Positive Lower Bound on the Maximum Cycle Crossing Ratio in One-Sided Crossing Minimization** in Graph Algorithms and Crossing Minimization. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch745D4D6.Domain6.TC3238_UniformCycleCrossingRatioOSCM` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3238` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Johannes Rauch, Dieter Rautenbach (2025-01-17), arXiv:2501.10183v1 [cs.DS], Cutwidth and Crossings (https://arxiv.org/abs/2501.10183) in Graph Algorithms and Crossing Minimization.

Background from the primary source abstract: We provide theoretical insights around the cutwidth of a graph and the One-Sided Crossing Minimization (OSCM) problem. OSCM was posed in the Parameterized Algorithms and Computational Experiments Challenge 2024, where the cutwidth of the input graph was the parameter in the parameterized track. We prove an asymptotically sharp upper bound on the size of a graph in terms of its order and cutwidth. As the number of so-called unsuited pairs is one of the factors that determine the difficulty of an OSCM instance, we provide a sharp upper bound on them in terms of the order $n$ and the cutwidth of the input graph. If the cutwidth is bounded by a constant, this implies an $\mathcal{O}(2^n)$-time algorithm, while the trivial algorithm has a running time of $\mathcal{O}(2^{n^2})$. At last, we prove structural properties of the so-called crossing numbers in an OSCM instance.

Verbatim excerpt from the primary source abstract: "At last, we prove structural properties of the so-called crossing numbers in an OSCM instance."

## Sources

- [Cutwidth and Crossings (arXiv:2501.10183)](https://arxiv.org/abs/2501.10183)
