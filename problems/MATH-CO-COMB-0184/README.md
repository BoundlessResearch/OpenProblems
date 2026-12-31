# Almost fair representation in the intersection of two matroids: does every partition of the ground set have a common independent set meeting each part $A_i$ in at least $\lfloor |A_i|/\zeta\rfloor-1$ elements?

## Question

Let $P,Q$ be matroids on the same finite ground set $V$ and let $\zeta=\max(\zeta(P),\zeta(Q))$, where $\zeta(M)=\max_{\emptyset\ne S\subseteq V}|S|/\operatorname{rank}(M|S)$ (so $\beta(M)=\lceil\zeta(M)\rceil$ is the least number of independent sets covering $V$). Is it true that for every partition $A_1,\dots,A_m$ of $V$ there is a set $S$ independent in both $P$ and $Q$ with $|S\cap A_i|\ge\lfloor |A_i|/\zeta\rfloor-1$ for every $i$?

## Known

Aharoni, Berger, Kotlar and Ziv (Electron. J. Combin. 24(4) (2017) P4.10, arXiv:1612.07652) state this as Conjecture 2.2 with the bound $\lfloor |A_i|/\zeta\rfloor-1$ (almost $1/\zeta$-fair); the abstract writes it as $|A_i|/k-1$ for $\beta(P),\beta(Q)\le k$. For a single matroid a set meeting every part in at least $\lfloor |A_i|/\zeta(P)\rfloor$ elements exists (their Theorem 2.1). The loss of 1 is necessary since the matching complex of $C_4$ with two perfect matchings as parts has no exactly fair representation, and the graphic matroid of $K_4$ together with its dual and the three perfect matchings as parts has no common independent set meeting all three parts at all (Example 2.6). The paper proves the weaker bound $(1/\zeta-1/|V|)|A_i|-1$ for partitions into two parts (Theorem 2.7). The conjecture was proved earlier for the intersection of two partition matroids with parts of size 2 (the independent sets of a path, via Borsuk's theorem; Aharoni, Alon, Berger, Chudnovsky, Kotlar, Loebl and Ziv, Fair representation by independent sets) and for the matching complex of $K_{n,n}$ with three parts. Akrami, Liu, Raj and Végh (Matroids are Equitable, arXiv:2507.12100, Corollary 1.2) verify it, in its form with the ground set partitioned into $k$ independent sets of both matroids, for a matroid and its dual on a ground set that is a disjoint union of two bases, with at most three parts. Re-checked in December 2026 with arXiv searches (title and all-field queries, including the 2025 paper that cites it), a web search and the OpenAI and Valency bulk-claim lists, which found no resolution or refutation. In a numerical check of all partitions of random small binary matroid pairs (see the README) no counterexample to the floor form was found.

In the primary source ([arXiv:1612.07652](https://arxiv.org/abs/1612.07652)), the authors state verbatim: "For a simplicial complex ${\mathcal C}$ denote by $\beta({\mathcal C})$ the minimal number of edges from ${\mathcal C}$ needed to cover the ground set."

## Sources

- [Fair representation in the intersection of two matroids](https://arxiv.org/abs/1612.07652)
- [Matroids are Equitable](https://arxiv.org/abs/2507.12100)
