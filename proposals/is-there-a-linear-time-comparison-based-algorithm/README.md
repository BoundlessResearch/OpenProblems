# Is there a linear-time comparison-based algorithm for directed $s$–$t$ bottleneck paths?

## Question

Given a directed graph with $n$ vertices, $m$ edges and real edge weights accessible only through pairwise comparisons, and vertices $s,t$, find the minimum over all $s$–$t$ paths of the maximum edge weight on the path. Is there an algorithm using $O(m+n)$ time (comparisons plus other operations)?

## Known

Egor Gorbachev (Bottleneck Paths Reduce to Deterministic Graphical Games and a Counterexample to a Claimed Linear-Time Algorithm, arXiv:2608.04279v2, 2026), abstract: "Whether directed s-t BP admits such an algorithm has remained open since Gabow and Tarjan gave their O(m log* n)-time algorithm", where "such" means linear-time comparison-based. The paper gives a counterexample to the deterministic linear-time comparison-based algorithm for deterministic graphical games claimed by Chechik, Kaplan, Thorup, Zamir and Zwick (STACS 2016) and reduces directed $s$–$t$ bottleneck path to these games in linear time. The same Chechik et al. paper gives a randomized $O(m\beta(m,n))$ comparison-based algorithm for directed bottleneck paths. The source does not require determinism, so a randomized linear-time algorithm would also answer it. Re-checked in December 2026: arXiv searches with several phrasings (including title searches), a web search, and the OpenAI and Valency bulk-claim lists found no resolution or claim.

## Sources

- [Bottleneck Paths Reduce to Deterministic Graphical Games and a Counterexample to a Claimed Linear-Time Algorithm](https://arxiv.org/abs/2608.04279)
