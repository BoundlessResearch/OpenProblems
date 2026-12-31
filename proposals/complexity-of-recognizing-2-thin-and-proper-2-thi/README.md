# Complexity of Recognizing 2-Thin and Proper 2-Thin Graphs

## Question

Let $G = (V, E)$ be a finite simple graph. An ordering $v_1, \dots, v_n$ of $V$ and a partition $(V^1, \dots, V^k)$ of $V$ are *consistent* if for every triple $r < s < t$ such that $v_r$ and $v_s$ belong to the same part ($V^i$) and $v_t v_r \in E$, we also have $v_t v_s \in E$. A graph $G$ is *$k$-thin* ($\operatorname{thin}(G) \le k$) if it admits a consistent ordering and $k$-partition. It is *proper $k$-thin* ($\operatorname{pthin}(G) \le k$) if there exist an ordering and a $k$-partition that are *strongly consistent*, meaning both the ordering and its reverse are consistent with the partition. Note that $1$-thin graphs are precisely the interval graphs, and proper $1$-thin graphs are precisely the proper interval graphs.

While recognizing $k$-thin graphs is NP-complete when $k$ is part of the input, what is the computational complexity (polynomial time vs. NP-complete) of recognizing **$2$-thin graphs** and **proper $2$-thin graphs**? (`arXiv:2104.03937v2`, Abstract & Section 1.3 Table 1.)

## Known

From the source abstract (arXiv:2104.03937):

> "The \emph{thinness} of a graph is a width parameter that generalizes some properties of interval graphs, which are exactly the graphs of thinness one."


- **Open for fixed $k \ge 2$:** Flavia Bonomo-Braberman and Gastón Abel Brito (`arXiv:2104.03937v2`, Section 1.3 & Table 1) survey the complexity landscape of thinness: recognizing $k$-thin graphs is polynomial-time solvable for $k = 1$ (interval graphs), NP-complete when $k$ is part of the input (Shitov 2019), and remains **open for every fixed $k \ge 2$**; recognizing proper $k$-thin graphs is polynomial-time solvable for $k = 1$ (proper interval graphs) and remains **open** both for fixed $k \ge 2$ and for input $k$.
- **Geometric and forbidden-pattern characterizations (`arXiv:2104.03937v2`):** Bonomo-Braberman and Brito characterize $2$-thin and proper $2$-thin graphs as blocking $2$-diagonal rectangle intersection graphs, as $B_1$/$B_2$-VPG grid-path intersection graphs with grounded constraints, and by forbidden ordered vertex patterns, and prove that independent $2$-thin (resp. proper independent $2$-thin) graphs equal interval bigraphs (resp. bipartite permutation graphs), giving polynomial-time recognition for those independent variants.
- **Confirmed open in 2025–2026:**
  - Bonomo-Braberman, Maqueda, and Pardal (`arXiv:2505.11382v1`, May 2025) solve proper $2$-thinness recognition in polynomial time on trees (obtaining minimal forbidden induced subgraphs and a characterization), while explicitly noting that recognition remains open for fixed $k$ and general graphs.
  - Rivero, Brandwein, and Bonomo-Braberman (`arXiv:2611.23576v1`, November 17, 2026) characterize proper thinness $\le 2$ on threshold and trivially perfect graphs (in linear time), while explicitly confirming that the complexity of computing $\operatorname{pthin}(G) \le 2$ remains open **even for cographs**.

## Lean statement

Formalized in [TC1155.lean](../../Boundless/Problems/Curated/TC1155.lean) via:

- A standalone unbounded-tape deterministic one-tape Turing machine ([`TM`](../../Boundless/Problems/Curated/TC1155.lean#L94-L100), [`run`](../../Boundless/Problems/Curated/TC1155.lean#L103-L110), [`polyBound`](../../Boundless/Problems/Curated/TC1155.lean#L125-L126), [`InP`](../../Boundless/Problems/Curated/TC1155.lean#L129-L130)) with prefix-free binary encoding [`encodeFinGraph`](../../Boundless/Problems/Curated/TC1155.lean#L223-L224) (avoiding the free `encode` and Word-RAM truncation defects in the batch file);
- [`IsConsistent`](../../Boundless/Problems/Curated/TC1155.lean#L247-L252), [`IsKThin`](../../Boundless/Problems/Curated/TC1155.lean#L256-L257), and [`IsProperKThin`](../../Boundless/Problems/Curated/TC1155.lean#L262-L264) defining $k$-thinness and proper $k$-thinness via `Equiv.Perm (Fin n)` and `Fin.revPerm.trans ord`;
- [`TwoThinRecognitionInP`](../../Boundless/Problems/Curated/TC1155.lean#L278-L279) (`InP TwoThinLang`) and companion [`ProperTwoThinRecognitionInP`](../../Boundless/Problems/Curated/TC1155.lean#L285-L286) (`InP ProperTwoThinLang`).
- Sanity theorems prove [`encodeFinGraph_injective`](../../Boundless/Problems/Curated/TC1155.lean#L226-L242), [`emptyGraph_is2Thin`](../../Boundless/Problems/Curated/TC1155.lean#L291-L293), and [`completeGraph_isProper2Thin`](../../Boundless/Problems/Curated/TC1155.lean#L297-L308).

## Sources

- Flavia Bonomo-Braberman and Gastón Abel Brito, *Intersection models and forbidden pattern characterizations for 2-thin and proper 2-thin graphs*, Discrete Appl. Math. (2023) / [arXiv:2104.03937](https://arxiv.org/abs/2104.03937) (v2, April 2023, Abstract & Sections 1.2–1.3).
- Flavia Bonomo-Braberman, Ignacio Maqueda, and Nina Pardal, *Trees with proper thinness 2*, [arXiv:2505.11382](https://arxiv.org/abs/2505.11382) (v1, May 2025).
- Barbara Rivero, Eric Brandwein, and Flavia Bonomo-Braberman, *Proper thinness at most 2: threshold and trivially perfect graphs*, [arXiv:2611.23576](https://arxiv.org/abs/2611.23576) (v1, November 2026).
