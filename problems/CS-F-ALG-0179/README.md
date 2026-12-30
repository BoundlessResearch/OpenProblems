# Complexity of Minimizing Inverse Geodesic Length on Trees

## Question

For a finite simple graph $G = (V, E)$, the *Inverse Geodesic Length* (IGL, also known as the Harary index or global efficiency) is defined as
$$\mathrm{IGL}(G) := \sum_{\{u, v\} \subseteq V} \frac{1}{d_G(u, v)},$$
where $d_G(u, v)$ is the shortest-path distance in $G$ (with $1/\infty = 0$). In the decision problem **MinIGL**, given a graph $G$, an integer vertex-deletion budget $k \ge 0$, and a rational target $\tau = \mathrm{num}/\mathrm{den} \ge 0$, one asks whether there exists a subset $S \subseteq V$ of size $|S| = k$ (equivalently $|S| \le k$) such that $\mathrm{IGL}(G - S) \le \tau$.

What is the computational complexity of **MinIGL** when the input graph $G$ is restricted to **trees** — in particular, is MinIGL on trees solvable in **polynomial time** (`P`)? (`arXiv:1811.03836v2`, Abstract & Section 1.)

## Known

- **Hardness on general & bounded-treewidth graphs (`arXiv:1811.03836v2`):** MinIGL is NP-hard and $\mathrm{W}[1]$-hard parameterized by treewidth, and cannot be solved in $2^{o(k + n + m)}$ time under the Exponential Time Hypothesis even on bipartite graphs with $n$ vertices and $m$ edges.
- **Subexponential algorithm on trees (`arXiv:1811.03836v2`, Serge Gaspers and Joshua Lau):** By proving that IGL is *balanced* on trees (there exists an optimal deletion set whose surviving components are sublinearly bounded or balanced), Gaspers and Lau obtain a subexponential $2^{O((n \log n)^{5/6})}$-time, polynomial-space algorithm on trees, as well as an $O(n \log^2 n)$-time algorithm for computing the distance distribution of a tree. Determining whether MinIGL on trees lies in **P** or is **NP-hard** remains open.

From the abstract of arXiv:1811.03836: "For any fixed measure $H$ that maps graphs to real numbers, the MinH problem is defined as follows: given a graph $G$, an integer $k$, and a target $\tau$, is there a set $S$ of $k$ vertices that can be deleted, so that $H(G - S)$ is at most $\tau$?"

## Lean statement

Formalized in [TC1160.lean](../../Boundless/Problems/Curated/TC1160.lean) via:

- Standalone deterministic one-tape Turing machine [`InP`](../../Boundless/Problems/Curated/TC1160.lean#L104-L108) with concrete self-delimiting binary instance encoding [`encodeMinIGLInst`](../../Boundless/Problems/Curated/TC1160.lean#L273-L275);
- Tree characterization [`IsTree`](../../Boundless/Problems/Curated/TC1160.lean#L191-L195), exact $n!$-scaled IGL threshold check [`ScaledIGLAtMost`](../../Boundless/Problems/Curated/TC1160.lean#L214-L228), and decision predicate [`MinIGLOnTreesYes`](../../Boundless/Problems/Curated/TC1160.lean#L232-L236);
- Target complexity question [`MinIGLOnTreesInP`](../../Boundless/Problems/Curated/TC1160.lean#L312-L313), plus sanity theorems [`encodeMinIGLInst_injective`](../../Boundless/Problems/Curated/TC1160.lean#L277-L304) and [`minIGL_K2_budget1`](../../Boundless/Problems/Curated/TC1160.lean#L316-L336).

## Sources

- Serge Gaspers and Joshua Lau, *Minimizing and Computing the Inverse Geodesic Length on Trees*, [arXiv:1811.03836](https://arxiv.org/abs/1811.03836) (v2, September 2019, Abstract & Sections 1–2).
