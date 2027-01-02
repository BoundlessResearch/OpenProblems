# Tight 3.869-Approximation Threshold for One-Pass Semi-Streaming Monotone Submodular Matching

## Question

Resolve the open problem **Tight 3.869-Approximation Threshold for One-Pass Semi-Streaming Monotone Submodular Matching** in Streaming and Dynamic Graph Algorithms — Submodular Matching. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch754D4D6.Domain6.TC3275_TightOnePassSubmodularMatchingThreshold` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3275` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from MohammadTaghi Hajiaghayi, Danny Mittal, Morteza Monemizadeh, Xinchen Yang (2026-12-17), arXiv:2612.27898v1 [cs.DS], The Complexity of Submodular Matching in Streams and Dynamic Graphs (https://arxiv.org/abs/2612.27898) in Streaming and Dynamic Graph Algorithms — Submodular Matching.

Background from the primary source abstract: We study maximum submodular matching when the edges of a graph arrive in a single pass in adversarial order, and when the graph changes by edge insertions and deletions. For monotone objectives on general simple graphs, we give a randomized one-pass semi-streaming $3.916$-approximation, improving the factor $3+2\sqrt{2}\approx 5.828$ of Levin and Wajc (SODA'2021), and we show that no randomized one-pass semi-streaming algorithm achieves a factor below $3.869$, even on simple bipartite graphs with unweighted coverage objectives and unlimited value queries. This separates submodular matching from cardinality matching, where greedy's factor of $2$ is optimal (Assadi, Jiang, and Xiang, 2026), and from weighted matching, where factors arbitrarily close to $2$ are possible (Paz and Schwartzman, SODA'2017). The same constants govern the fully dynamic setting. Against an oblivious adversary, we maintain a $3.978$-approximation with polylogarithmically many value queries per update in the worst case, improving the factor $8+\varepsilon$ of Banihashem et al. (ICALP'2025), and we show that no factor below $3.869$ can be maintained with polylogarithmically many queries per update. For nonnegative objectives that need not be monotone, we give a one-pass $4.112$-approximation and a dynamic $5.317$-approximation, the first dynamic constant factor with polylogarithmic query complexity. With polynomially many queries, no one-pass algorithm achieves a factor below $3.956$, and no dynamic algorithm with polylogarithmically many queries per update does either. We also extend our results to $b$-matching, hypergraph matching, and multigraphs.

Verbatim excerpt from the primary source abstract: "We also extend our results to $b$-matching, hypergraph matching, and multigraphs."

## Sources

- [The Complexity of Submodular Matching in Streams and Dynamic Graphs (arXiv:2612.27898)](https://arxiv.org/abs/2612.27898)
