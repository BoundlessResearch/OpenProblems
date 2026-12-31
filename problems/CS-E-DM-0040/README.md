# Polynomial-Time 2-Approximation for Fair Max-Min Diversification in General Metrics

## Question

Given an $n$-point finite metric space $(X, d)$ partitioned into $m$ disjoint groups $X_1, \dots, X_m$ and integer quotas $k_1, \dots, k_m \ge 0$ with $k = \sum_{i=1}^m k_i$, the **Fair Max-Min Diversification (FMMD)** problem asks for a subset $S \subseteq X$ satisfying exact group fairness $|S \cap X_i| = k_i$ for every $i \in [m]$ that maximizes the minimum pairwise distance
$$\operatorname{div}(S) := \min_{\substack{x, y \in S \\ x \neq y}} d(x, y).$$

Without fairness constraints ($m = 1$), Gonzalez's greedy algorithm achieves a tight $2$-approximation in general metrics, and no polynomial-time $(2 - \varepsilon)$-approximation exists unless $\mathrm{P} = \mathrm{NP}$.

**Open Problem (Addanki, McGregor, Meliou, and Moumoulidou, ICDT 2022, Section 6):** Does there exist a polynomial-time $2$-approximation algorithm for Fair Max-Min Diversification with exact fairness constraints in general metric spaces, or can the inapproximability lower bound be improved strictly beyond factor $2$?

## Known

- **ICDT 2021–2022 baselines:** Moumoulidou, McGregor, and Meliou (ICDT 2021) introduced FMMD, noted the factor-$2$ NP-hardness inherited from unconstrained Max-Min Diversification, and gave a $(3m - 1)$-approximation for general $m$ (and a $4$-approximation for $m = 2$). Addanki et al. (ICDT 2022) improved exact-fairness approximation to $m + 1$ in linear time, and introduced a ball LP yielding a randomized $2$-approximation satisfying fairness only in expectation and a $6$-approximation satisfying $(1 - \varepsilon)$-approximate fairness.
- **September 2026 breakthroughs:** Two preprints in September 2026 made major progress on exact-fairness constant-factor approximation in general metrics:
  - Mahabadi, Narayanan, and Sivashankar (`arXiv:2609.36513`, Sep 2026) gave the first constant-factor approximation with exact fairness in $f(m) \cdot \operatorname{poly}(n)$ time via local search (including a $6$-approximation for generalized lower/upper color bounds).
  - Trinh (`arXiv:2609.34269`, Sep 2026) refined Addanki et al.'s ball LP to obtain a polynomial-time $4$-approximation to the optimal value, an $n^{O(1)} 2^{O(k)}$ exact-fairness $4$-approximation, and proved that **no rounding of the ball LP can achieve an approximation factor better than $4$ with exact fairness**.
- **Remaining gap:** Achieving a polynomial-time $2$-approximation (or even a $\operatorname{poly}(n, m)$-time constant-factor approximation for arbitrary $m$, or a hardness bound strictly above $2$) remains open.
- **Lean 4 formalization note:** Staged prose-only; the batch's `DB1132_DeterministicTwoApproxFairMaxMin` omitted the distance matrix `I.dist` and group assignment `I.group` from `encodeFairMetric` and parameterized over a free uninterpreted decoder `decodeSel`.

In the primary source ([arXiv:2201.06678](https://arxiv.org/abs/2201.06678)), the authors state verbatim: "We first show that the problem can be solved exactly in one dimension."

## Sources

- Raghavendra Addanki, Andrew McGregor, Alexandra Meliou, and Zafeiria Moumoulidou, *Improved Approximation and Scalability for Fair Max-Min Diversification*, 25th International Conference on Database Theory (ICDT 2022), LIPIcs Vol. 220, Article 7, pp. 7:1–7:21, [`LIPIcs.ICDT.2022.7`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol220-icdt2022/LIPIcs.ICDT.2022.7/LIPIcs.ICDT.2022.7.pdf) (Section 6 Conclusion, p. 7:18; also [`arXiv:2201.06678`](https://arxiv.org/abs/2201.06678)).
- Sepideh Mahabadi, Shyam Narayanan, and Varun Sivashankar, *Local Search for Fair Max-Min Diversification*, [`arXiv:2609.36513`](https://arxiv.org/abs/2609.36513), September 29, 2026.
- Khai Trinh, *Rounding the Ball LP for Fair Max-Min Diversification*, [`arXiv:2609.34269`](https://arxiv.org/abs/2609.34269), September 28, 2026.
- Zafeiria Moumoulidou, Andrew McGregor, and Alexandra Meliou, *Diverse Data Selection under Fairness Constraints*, ICDT 2021, LIPIcs Vol. 186, Article 13, [`doi:10.4230/LIPIcs.ICDT.2021.13`](https://doi.org/10.4230/LIPIcs.ICDT.2021.13).
