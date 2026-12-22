# The $j$-Santaló conjecture: does $\prod_{i=1}^k|K_i|\le|B_j^n|^k$ hold for every tuple of $\mathcal E_j$-polar symmetric convex bodies when $3\le j<k$ ($k\ge 4$)?

## Question

Fix $n \ge 1$, an integer $k \ge 4$, and an orthonormal basis $\{e_1, \dots, e_n\}$ of $\mathbb{R}^n$; for a vector $x \in \mathbb{R}^n$, write $x(l) = \langle x, e_l \rangle$. For $3 \le j < k$, let $s_j$ be the elementary symmetric polynomial of degree $j$ in $k$ variables, set $\mathcal{S}_j(x_1, \dots, x_k) = \sum_{l=1}^n s_j\bigl(x_1(l), \dots, x_k(l)\bigr)$, and define $\mathcal{E}_j = \mathcal{S}_j / \binom{k}{j}$. A *convex body* in $\mathbb{R}^n$ is a compact convex set with non-empty interior. A tuple $(K_1, \dots, K_k)$ of origin-symmetric convex bodies in $\mathbb{R}^n$ satisfies the $\mathcal{E}_j$-polarity condition if $\mathcal{E}_j(x_1, \dots, x_k) \le 1$ for all $x_i \in K_i$ ($1 \le i \le k$). Let $B_j^n = \{x \in \mathbb{R}^n : \sum_{l=1}^n |x(l)|^j \le 1\}$ be the closed $\ell_j^n$ unit ball with respect to the same orthonormal basis $\{e_1, \dots, e_n\}$, and let $|\cdot|$ denote $n$-dimensional Lebesgue volume. The $j$-Santaló conjecture asserts that for all origin-symmetric convex bodies $K_1, \dots, K_k$ satisfying the $\mathcal{E}_j$-polarity condition,
$$\prod_{i=1}^k |K_i| \le |B_j^n|^k,$$
with equality attained at $K_1 = \dots = K_k = B_j^n$. Does this inequality hold for all origin-symmetric convex bodies in the open range $3 \le j < k$ ($k \ge 4$)?

## Known

Posed by Pavlos Kalantzopoulos and Christos Saroglou ("On a $j$-Santaló Conjecture", arXiv:2203.14815v2; *Geometriae Dedicata* 217(5), 2023, doi:10.1007/s10711-023-00832-9), Conjecture 1.3. In the introduction of arXiv:2203.14815v2, they write verbatim (with citation `\cite{KW}` to Kolesnikov–Werner): *"In the spirit of [Kolesnikov–Werner], for each $j\in\{2,\ldots,k\}$, we conjecture a sharp Santaló type inequality (we call it $j$-Santaló conjecture) for many sets (or more generally for many functions), which we are able to confirm in some cases, including the case $j=k$ and the unconditional case."* In the immediately following sentences, they review the classical Blaschke–Santaló inequality, the Kolesnikov–Werner conjecture, and the unconditional symmetry assumptions (unconditionality with respect to the same orthonormal basis $\{e_1, \dots, e_n\}$).

Kalantzopoulos and Saroglou prove (Theorem 1.6) three cases: all $K_i$ unconditional (with respect to $\{e_1, \dots, e_n\}$); $j = k$; and $j$ even with $K_3, \dots, K_k$ unconditional (with a functional analogue in Theorem 1.7). In June 2026, an unrefereed preprint by Shibing Chen, Yuanyuan Li, Dongmeng Xi, and Zhe-Feng Xu ("The many-body Blaschke-Santaló type inequality via optimal transport", arXiv:2606.30579, 29 June 2026) proves the sharp **$j = 2$** case $\prod_{i=1}^k |K_i| \le |B_2^n|^k$ (pending peer review). Relatedly, Böröczky, Patsalos, and Saroglou (arXiv:2602.20325, February 2026) confirm Keith Ball's 1986 Santaló-type inequality. Thus the remaining open regime of Conjecture 1.3 is $3 \le j < k$ ($k \ge 4$), for which no resolution was found through December 2026.

## Sources

- [On a $j$-Santaló Conjecture (arXiv:2203.14815)](https://arxiv.org/abs/2203.14815)
- [Geometriae Dedicata 217(5), 2023 (doi:10.1007/s10711-023-00832-9)](https://doi.org/10.1007/s10711-023-00832-9)
- [On Ball's conjectured Santaló type inequality (arXiv:2602.20325)](https://arxiv.org/abs/2602.20325)
- [The many-body Blaschke-Santaló type inequality via optimal transport (arXiv:2606.30579)](https://arxiv.org/abs/2606.30579)
