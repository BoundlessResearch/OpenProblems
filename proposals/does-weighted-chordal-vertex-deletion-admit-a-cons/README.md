# Does Weighted Chordal Vertex Deletion admit a constant-factor approximation?

## Question

Given a simple undirected graph $G$ with non-negative integer vertex weights, Weighted Chordal Vertex Deletion asks for a minimum-weight vertex set $S$ whose deletion makes $G$ chordal (no induced cycle of length $\ge 4$). Is there a deterministic polynomial-time algorithm that outputs a chordal deletion set of weight at most $\alpha\cdot\mathrm{OPT}$ for some fixed constant $\alpha\ge 1$?

## Known

Ahn, Kim and Lee ("Towards constant-factor approximation for chordal / distance-hereditary vertex deletion", ISAAC 2020, arXiv:2009.00809) state verbatim: "Block graphs, 3-leaf power graphs, and interval graphs are known to admit constant-factor approximation algorithms, but the question is open for chordal graphs and distance-hereditary graphs." The best known approximation ratio for Chordal Vertex Deletion is $O(\log^2 n)$, and no constant-factor algorithm is known. Distinct from CS-F-ALG-0109 (single-exponential FPT for Chordal Vertex Deletion) and CS-F-ALG-0115 (a $\mathrm{OPT}_{\mathrm{WVC}}+\mathrm{OPT}_{\mathrm{ChVD}}$ vertex-cover bound). No 2025--2026 resolution was found.

## Sources

- [Towards constant-factor approximation for chordal / distance-hereditary vertex deletion (ISAAC 2020)](https://arxiv.org/abs/2009.00809)
