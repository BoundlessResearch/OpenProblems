# Edge Perturbation Conjecture for Higher-Order Derivatives in First-Passage Percolation

## Question

Consider discrete two-valued first-passage percolation (FPP) on the finite $d$-dimensional grid box
$$V_{d,n} = \{x \in \mathbb{Z}^d : -2n \le x_i \le 2n \text{ for all } 1 \le i \le d\}$$
with $d \ge 2$, $n \ge 1$, and undirected nearest-neighbor edge set $W_{d,n}$. Fix two edge weights $0 < a < b$ and an environment $\omega \in \{a, b\}^{W_{d,n}}$, and let $f(u, v, \omega)$ denote the minimal passage time between vertices $u, v \in V_{d,n}$. For any finite set of edges $S \subseteq W_{d,n}$ of size $k = |S| \ge 2$, define the order-$k$ environment derivative via Eq. (3) of Matić, Radoičić, and Stefanica:
$$\partial_S f(u, v, \omega) = \sum_{\theta : S \to \{a, b\}} (-1)^{|\{s \in S \,:\, \theta(s) = a\}|} f\bigl(u, v, \omega|_{S \leftarrow \theta}\bigr).$$
Does the sharp deterministic bound
$$\bigl|\partial_S f(u, v, \omega)\bigr| \le \binom{k - 2}{\lfloor (k - 1) / 2 \rfloor} (b - a)$$
always hold for every $d \ge 2$, $n \ge 1$, $0 < a < b$, $k \ge 2$, vertices $u, v \in V_{d,n}$, edge subset $S \subseteq W_{d,n}$ of size $k$, and environment $\omega$?

## Known

This problem is **Conjecture 1.4** in Ivan Matić, Radoš Radoičić, and Dan Stefanica, *Fourier levels and almost sure bounds on higher-order derivatives in first-passage percolation* (`arXiv:2504.08938v4`, May 2026). Using discrete edge-perturbation combinatorics and Fourier-level analysis, the authors establish this bound unconditionally for orders $k = 2, 3, 4$ (Theorems 1.2 and 1.3), and construct explicit disjoint-lane environments showing that the central binomial coefficient $\binom{k - 2}{\lfloor (k - 1) / 2 \rfloor}$ is optimal for every order $k \ge 2$. The general bound for $k \ge 5$ remains open.

From the abstract of arXiv:2504.08938: "We conjecture that these are the correct bounds for all $k$, and we construct explicit environments showing that these extreme values can indeed be attained."

## Lean statement

Formalized in [`FM569.lean`](../../Boundless/Problems/Curated/FM569.lean) as [`DriveCurated.Batch186.FM569.EdgePerturbationConjecture`](../../Boundless/Problems/Curated/FM569.lean#L279-L285). The file encodes box vertices `BoxVert d n := Fin d → Fin (4 * n + 1)` and canonical undirected nearest-neighbor edges `BoxEdge d n`, computes minimal passage times [`fppTime`](../../Boundless/Problems/Curated/FM569.lean#L253-L254) as `Finset.inf'` over walks of length at most `(4 * n + 1) ^ d` (proved nonempty via [`validWalks_nonempty`](../../Boundless/Problems/Curated/FM569.lean#L238-L245)), and defines the order-`|S|` derivative [`envDeriv`](../../Boundless/Problems/Curated/FM569.lean#L263-L267). Sanity theorems verify [`fppCentralBinom_2`](../../Boundless/Problems/Curated/FM569.lean#L287)–[`fppCentralBinom_6`](../../Boundless/Problems/Curated/FM569.lean#L291) (`1, 1, 2, 3, 6`), singleton reduction [`envDeriv_singleton`](../../Boundless/Problems/Curated/FM569.lean#L295-L350), and self-passage [`fppTime_self_eq_zero`](../../Boundless/Problems/Curated/FM569.lean#L353-L372).

## Sources

- [Fourier levels and almost sure bounds on higher-order derivatives in first-passage percolation (Matić, Radoičić, Stefanica, May 2026, arXiv:2504.08938v4)](https://arxiv.org/abs/2504.08938)
