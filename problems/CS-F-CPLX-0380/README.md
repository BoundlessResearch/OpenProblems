# Do degree-$o(\log^2 n)$ polynomials fail to find an independent set of size $0.9\log_2 n$ in $G(n,1/2)$?

## Question

Let $G\sim G(n,1/2)$ be the Erdős–Rényi random graph, whose independence number is $(2-o(1))\log_2 n$ while greedy reaches $(1-o(1))\log_2 n$. Is it true that for every degree schedule $D(n)=o(\log^2 n)$, no degree-$D(n)$ multilinear polynomial algorithm in the edge-indicator variables outputs, with probability at least $1/2$ over $G(n,1/2)$, an independent set of size at least $0.9\log_2 n$ (for all sufficiently large $n$)?

## Known

Gamarnik, Kızıldağ and Warnke ("Optimal Hardness of Online Algorithms for Large Independent Sets", arXiv:2504.11450v2) state this as Conjecture 1.1, verbatim: "On $\mathbb{G}(n,1/2)$, no degree $o(\log^2 n)$ polynomial finds an independent set of size $0.9\log_2 n$." The target $0.9\log_2 n$ lies strictly below the greedy threshold $\log_2 n$, so the conjecture asserts that low-degree polynomial (LDP) algorithms "perform much worse than the greedy on dense random graphs". The paper proves hardness only for a broad class of online algorithms (and cites overlap-gap evidence); it writes that LDP algorithms "are conjectured to fail even in regimes where greedy succeeds" and presents the LDP statement as an open AIM low-degree-workshop conjecture, not a theorem. This is distinct from Karp's algorithmic polynomial-time question of reaching $(1+\varepsilon)\log_2 n$ above greedy (CS-F-GRPH-0561, from the same paper): that asks whether SOME polynomial-time algorithm beats greedy from above, whereas this asks whether a restricted (low-degree) class fails even below greedy. arXiv and web searches in 2025–2026 found no resolution.

## Sources

- [Optimal Hardness of Online Algorithms for Large Independent Sets](https://arxiv.org/abs/2504.11450)
