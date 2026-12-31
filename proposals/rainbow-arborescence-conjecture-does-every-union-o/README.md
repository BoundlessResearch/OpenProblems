# Rainbow Arborescence Conjecture: does every union of $n-1$ spanning arborescences on $n$ vertices contain a rainbow spanning arborescence?

## Question

Let $A_1,\dots,A_{n-1}$ be spanning arborescences on the same vertex set of size $n\ge2$, possibly with different roots, and let $G$ be their disjoint union (parallel arcs of different colours are allowed). Must $G$ contain a spanning arborescence that contains exactly one arc of each $A_i$?

## Known

Bérczi, Király, Yamaguchi and Yokoi (Rainbow Arborescence Conjecture, arXiv:2412.15457v2, December 2025) state it as Conjecture 1.1, proposed by Yokoi, motivated by the Ryser–Brualdi–Stein conjecture and the Aharoni–Kotlar–Ziv matroid generalization. They prove it for $n\le6$ (Corollary 4.6), verify it by computer for $n\le8$ (Remark 4.7), observe that it is easy when all arborescences share a root, prove it when the underlying undirected graph is a cycle (Theorem 4.9), and show that deciding whether a rainbow arborescence with a fixed root exists is NP-complete. Bai, Bérczi and Siemelink (arXiv:2511.18263, November 2025), Remark 3.6: "Although several partial results are known [2, 3], the conjecture remains open in full generality." Re-checked in December 2026: arXiv searches with several phrasings (including title searches), a web search, and the OpenAI and Valency bulk-claim lists found no resolution or claim. Related: MATH-CO-COMB-0094 (Ryser's conjecture on transversals of Latin squares).

## Sources

- [Rainbow Arborescence Conjecture](https://arxiv.org/abs/2412.15457)
- [Approximating maximum properly colored forests via degree bounded independent sets](https://arxiv.org/abs/2511.18263)
