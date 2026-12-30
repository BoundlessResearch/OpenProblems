# Quasilinear-Time Algorithm for Constant-Bounded Unrooted Tree Edit Distance

## Question

Given two unrooted ordered edge-labeled trees $T_1, T_2$ of total size $n$ and a constant threshold $k = O(1)$, the **bounded unweighted unrooted tree edit distance** problem asks whether $T_1$ can be transformed into $T_2$ using at most $k$ unit-cost elementary operations consisting of edge contraction (preserving the cyclic order of remaining edges around vertices), edge insertion (inverse of contraction), and edge relabeling.

**Open Problem (`arXiv:2105.02428v2` / `LIPIcs.ICALP.2021.12`, Section 5):** When the distance bound $k = O(1)$ is constant, can bounded unweighted unrooted tree edit distance be solved in quasilinear time $\tilde{O}(n) = O(n \operatorname{polylog} n)$?

## Known

- For **unbounded** unrooted ordered tree edit distance, Klein (1998) gave an $O(n^3 \log n)$-time algorithm, Dudek and Gawrychowski (2018, `arXiv:1804.10186`) improved the bound to $O(n^3)$, and Pióro (ESA 2023, `arXiv:2304.08632v2`) achieved a subcubic $\tilde{O}(n^{2.9417})$ algorithm.
- For **rooted** ordered trees with unweighted unit-cost operations bounded by $k$, Touzet (2005) gave an $O(nk^3)$ algorithm; Akmal and Jin (`LIPIcs.ICALP.2021.12`, Theorem 1) improved this to $O(nk^2 \log n)$ (quasilinear for $k = O(1)$), and Kociumaka and Shahali (ESA 2025, `arXiv:2507.02701v1`) improved rooted bounded TED to $O(n + k^6 \log k)$ (see also Hu, Kociumaka, Nogler, and Saha, `arXiv:2610.22250`, 2026 for approximate, sublinear, and dynamic rooted TED).
- Akmal and Jin (Section 5) observe that extending their rooted algorithm across all rootings of $T_2$ can incur $\Omega(n)$ relevant subproblems per DP boundary even when $k = O(1)$, yielding only a near-quadratic algorithm for constant-bounded unrooted TED and leaving quasilinear time open.

In the primary source ([arXiv:2105.02428](https://arxiv.org/abs/2105.02428)), the authors state verbatim: "It can be computed in $O(n^3)$ time [Demaine, Mozes, Rossman, and Weimann, ICALP 2007], and fine-grained hardness results suggest that the weighted version of this problem cannot be solved in truly subcubic time unless the APSP conjecture is false [Bringmann, Gawrychowski, Mozes, and Weimann, SODA 2018]."

## Sources

- Shyan Akmal and Ce Jin, "Faster Bounded Tree Edit Distance", 48th International Colloquium on Automata, Languages, and Programming (ICALP 2021), LIPIcs Vol. 198, Article 12, [arXiv:2105.02428v2](https://arxiv.org/abs/2105.02428), May 5, 2021, Sections 1.1 and 5.
- Jakub Pióro, "Subcubic algorithm for (Unweighted) Unrooted Tree Edit Distance", ESA 2023, [arXiv:2304.08632v2](https://arxiv.org/abs/2304.08632), Sep 11, 2023.
- Tomasz Kociumaka and Elahe Shahali, "Faster Algorithm for Bounded Tree Edit Distance in the Low-Distance Regime", ESA 2025, [arXiv:2507.02701v1](https://arxiv.org/abs/2507.02701), Jul 3, 2025.
