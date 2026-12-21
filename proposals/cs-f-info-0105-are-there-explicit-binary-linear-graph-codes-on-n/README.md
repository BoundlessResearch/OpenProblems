# Are there explicit binary linear graph codes on non-bipartite graphs with the optimal rate $(1-\delta)^2-o(1)$ against $\delta N$ vertex erasures?

## Question

Fix delta in [0,1) and eta>0. An [N,delta]_2 graph code is a subspace C of the space of symmetric N x N matrices over F_2 with zero diagonal such that for every vertex set S with |S|<=delta N the only codeword that vanishes on all pairs of vertices outside S is 0; its rate is dim C divided by N(N-1)/2, and it is at most (1-delta)^2 (up to o(1)) by erasing a single pattern. Is there an explicit construction, that is, an algorithm that on input 1^N outputs a generator matrix of such a code C_N in time polynomial in N, with rate at least (1-delta)^2-eta for all sufficiently large N?

## Known

Chen, Cheraghchi and Shagrithaya (arXiv:2504.03090v2, 2026-12-09; v1 2025-04-03, Section 8) write that "it remains an interesting open problem to construct [N, delta]_q-graph codes achieving the optimal rate R = (1 - delta)^2 - o(1). We have resolved this problem for bipartite graph codes, but the question for the non-bipartite case remains open." Existence is known since random linear graph codes attain rate (1-delta)^2-eta (Kopparty, Potukuchi and Sha, "Error-correcting graph codes", arXiv:2406.13867, Proposition 3.1, recalled as their Proposition 11), and the bound (1-delta)^2 cannot be beaten, so the open question is explicitness. Over the binary alphabet the best explicit rates are 1-2delta for delta<1/2 (reference [YY19] of the 2025 paper) and (1-delta^(1/3))^6-o(1) (Kopparty, Potukuchi and Sha); the best strongly explicit rate is (1-sqrt(delta))^4-o(1), their Theorem 38 in Section 7 of v2, with quasi-linear encoding and decoding. Their explicit optimal rate for bipartite codes of any dimensions is (1-delta_row)(1-delta_col)-o(1). arXiv title and abstract searches and a web search in December 2026 found no explicit optimal-rate non-bipartite construction; arXiv:2609.01474 (node-erasure codes on complete graphs) studies a different, exact-redundancy question.

## Sources

- [Optimal Erasure Codes and Codes on Graphs](https://arxiv.org/abs/2504.03090)
- [Error-Correcting Graph Codes](https://arxiv.org/abs/2406.13867)
