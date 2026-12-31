# Parameterized Complexity of Edge (2,2)-Partization

## Question

For fixed integers $r, \ell \ge 0$, a graph $G = (V, E)$ is an *$(r, \ell)$-graph* if its vertex set $V(G)$ can be partitioned into $r$ independent sets and $\ell$ cliques. In particular, $(2,0)$-graphs are bipartite graphs and $(1,1)$-graphs are split graphs. While recognizing $(r,\ell)$-graphs is NP-complete whenever $r \ge 3$ or $\ell \ge 3$, it is polynomial-time solvable whenever $r, \ell \le 2$.

In the **Edge $(2,2)$-Partization** problem (parameterized by $k$), given a finite simple graph $G = (V, E)$ and an integer $k \ge 0$, decide whether there exists an edge subset $F \subseteq E(G)$ of size $|F| \le k$ such that $G - F$ is a $(2,2)$-graph (i.e., $V(G)$ can be partitioned into two independent sets and two cliques).

Is **Edge $(2,2)$-Partization** fixed-parameter tractable ($\mathrm{FPT}$) parameterized by $k$, or is it $\mathrm{W}[1]$-hard? This is highlighted by Sudeshna Kolay and Fahad Panolan (`arXiv:1504.08120v1`, Abstract, Section 1 & Figure 2) as the sole remaining open case in the parameterized complexity dichotomy for Vertex/Edge $(r,\ell)$-Partization with $r, \ell \le 2$.

## Known

From the source abstract (arXiv:1504.08120):

> "For fixed integers $r,\ell \geq 0$, a graph $G$ is called an {\em $(r,\ell)$-graph} if the vertex set $V(G)$ can be partitioned into $r$ independent sets and $\ell$ cliques."


- **Completed vertex-deletion dichotomy (`arXiv:1504.08120v1`):** Kolay and Panolan show that **Vertex $(r,\ell)$-Partization** is $\mathrm{FPT}$ for every $(r,\ell) \in \{1,2\}^2$ (specifically solving $(2,1)$, $(1,2)$, and $(2,2)$ via iterative compression in time $3.3146^k n^{O(1)}$, alongside $O(\sqrt{\log n})$-approximations and randomized polynomial Turing kernels).
- **Solved edge-deletion cases:** Edge $(2,0)$-Partization (Edge Odd Cycle Transversal) is solvable in $2^k n^{O(1)}$ time (Guo et al.); Edge $(1,1)$-Partization (Split Edge Deletion) is solvable in $2^{O(\sqrt{k\log k})} n^{O(1)}$ time with a polynomial kernel (Ghosh et al.); Edge $(0,1)$, $(1,0)$, and $(0,2)$ are polynomial-time solvable; and Kolay and Panolan (`arXiv:1504.08120v1`) prove that **Edge $(2,1)$-Partization** (in $2^{k + o(k)} n^{O(1)}$ time) and **Edge $(1,2)$-Partization** are $\mathrm{FPT}$.
- **Remaining open boundary:** For $(r,\ell) = (2,2)$, no edge-deletion $\mathrm{FPT}$ algorithm or $\mathrm{W}[1]$-hardness proof is known; the kernelization complexity (polynomial kernel vs. lower bound) of Edge $(2,1)$, $(1,2)$, $(2,2)$ and Vertex $(2,1)$, $(1,2)$, $(2,2)$ also remains open. (Follow-up work `arXiv:1512.04200v1` studies Vertex Partization on perfect graphs parameterized by $k+r+\ell$, leaving general-graph Edge $(2,2)$-Partization open.)

## Lean statement

Formalized in [DB963.lean](../../Boundless/Problems/Curated/DB963.lean) via:

- A standalone unbounded-tape deterministic one-tape Turing machine model ([`TM`](../../Boundless/Problems/Curated/DB963.lean#L88-L94), [`run`](../../Boundless/Problems/Curated/DB963.lean#L98-L105), [`IsComputableNatFun`](../../Boundless/Problems/Curated/DB963.lean#L215-L217), [`InFPT`](../../Boundless/Problems/Curated/DB963.lean#L222-L228)) avoiding free `encode` functions and `logBound` truncation;
- [`IsTwoTwoGraph`](../../Boundless/Problems/Curated/DB963.lean#L235-L238) and [`IsYesEdge22`](../../Boundless/Problems/Curated/DB963.lean#L250-L254) faithfully defining $(2,2)$-graphs (`2` independent sets + `2` cliques) and at-most-$k$-edge deletions;
- [`encodeEdge22Inst`](../../Boundless/Problems/Curated/DB963.lean#L257-L259) and [`decodeParam`](../../Boundless/Problems/Curated/DB963.lean#L284-L287) encoding `(k, n, adj)` prefix-free in binary;
- [`Edge22PartizationInFPT`](../../Boundless/Problems/Curated/DB963.lean#L302-L303) formalizing `InFPT Edge22Lang decodeParam`.
- Sanity theorems prove [`encodeEdge22Inst_injective`](../../Boundless/Problems/Curated/DB963.lean#L261-L281), [`decodeParam_encodeEdge22Inst`](../../Boundless/Problems/Curated/DB963.lean#L289-L292), [`emptyGraph_isYesEdge22`](../../Boundless/Problems/Curated/DB963.lean#L316-L321), and [`bipartite_isTwoTwoGraph`](../../Boundless/Problems/Curated/DB963.lean#L324-L341).

## Sources

- Sudeshna Kolay and Fahad Panolan, *Parameterized Algorithms for Deletion to $(r,\ell)$-graphs*, FSTTCS 2015 (LIPIcs 45, 420–433) / [arXiv:1504.08120](https://arxiv.org/abs/1504.08120) (v1, April 2015, Abstract, Section 1 & Figure 2).
- Sudeshna Kolay, Fahad Panolan, Venkatesh Raman, and Saket Saurabh, *Parameterized Algorithms on Perfect Graphs for deletion to $(r,\ell)$-graphs*, MFCS 2016 / [arXiv:1512.04200](https://arxiv.org/abs/1512.04200) (v1, December 2015).
