# Deterministic Polynomial-Time Exact Matching on Graph Classes Satisfying the Weak Karzanov Property

## Question

In the **Exact Matching** ($\mathrm{EM}$) problem introduced by Papadimitriou and Yannakakis (1982), we are given an undirected graph $G = (V, E)$ whose edges are colored red or blue and an integer $k \ge 0$, and asked whether $G$ contains a perfect matching with exactly $k$ red edges. While $\mathrm{EM}$ has been known to lie in $\mathrm{RNC} \subseteq \mathrm{RP}$ since Mulmuley, Vazirani, and Vazirani (1987), finding a deterministic polynomial-time algorithm remains a central open problem in derandomization.

El Maalouly, Haslebacher, and Wulf (`LIPIcs.STACS.2024.33`, Definition 13) say that a colored graph $(G, c)$ satisfies **Karzanov's weak property** if for any two perfect matchings $M, M'$ of $G$ and any integer $k$ with $r(M) \le k \le r(M')$, there exists a perfect matching $M''$ with $r(M'') \in \{k, k + 1\}$, where $r(\cdot)$ counts red edges. They proved that all colored **strongly chordal** graphs (hence all **interval** graphs) and all colored **bipartite chordal** graphs (hence all **bipartite interval** graphs) satisfy Karzanov's weak property, yielding a deterministic polynomial-time algorithm that finds a perfect matching with either $k - 1$ or $k$ red edges (or rules out a solution), while leaving exact achievement of $k$ unresolved.

**Open Problem (`LIPIcs.STACS.2024.33`, Section 5):** Can one find a deterministic polynomial-time algorithm for the Exact Matching problem on those graph classes where Karzanov's weak property holds—specifically interval graphs, bipartite interval graphs, strongly chordal graphs, and bipartite chordal graphs?

## Known

- El Maalouly, Haslebacher, and Wulf (`LIPIcs.STACS.2024.33`, Theorem 12 & Lemma 14; `arXiv:2401.03924`) solved Exact Matching in deterministic polynomial time on graph classes satisfying the full Karzanov property (complete $r$-partite graphs, unit interval graphs, bipartite unit interval graphs, chain graphs) and on graphs satisfying the path-shortening property (bounded neighborhood diversity, $K_{t,t}$-free graphs), while proving that interval, bipartite interval, strongly chordal, and bipartite chordal graphs satisfy Karzanov's weak property.
- For the bipartite subclasses (bipartite interval and bipartite chordal graphs), an unrefereed preprint by Du (`arXiv:2604.01571`, Apr 2026) claims a deterministic $O(n^6)$ algorithm for Exact Matching on all bipartite graphs via tight-cut brace decomposition (with a Lean 4 formalization reducing the claim to eight explicit hypotheses).
- Even if bipartite Exact Matching is settled, the **non-bipartite** graph classes satisfying Karzanov's weak property—**interval graphs** and **strongly chordal graphs**—remain completely open for deterministic polynomial-time Exact Matching. On general $n$-vertex graphs, Goel (`arXiv:2612.04427`, Dec 2026) obtained deterministic subexponential $2^{n^{o(1)}}$ time conditional on November 2026 permanent circuit lower bounds, leaving deterministic polynomial time open.

In the primary source ([arXiv:2401.03924](https://arxiv.org/abs/2401.03924)), the authors state verbatim: "In the Exact Matching problem, we are given a graph whose edges are colored red or blue and the task is to decide for a given integer k, if there is a perfect matching with exactly k red edges."

## Sources

- Nicolas El Maalouly, Sebastian Haslebacher, and Lasse Wulf, "On the Exact Matching Problem in Dense Graphs", *STACS 2024*, [LIPIcs.STACS.2024.33](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2024.33) ([arXiv:2401.03924](https://arxiv.org/abs/2401.03924)), Sections 2, 4.3, and 5.
- Yuefeng Du, "Bipartite Exact Matching in P", [arXiv:2604.01571](https://arxiv.org/abs/2604.01571) (2026).
- Dave Goel, "Deterministic Exact Matching in Subexponential Time", [arXiv:2612.04427](https://arxiv.org/abs/2612.04427) (2026).
