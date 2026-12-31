# Color-Independent Constant-Factor Approximation for gamma-Colorful F-Supplier Clustering

## Question

Let $(X, d)$ be a finite metric space partitioned into facilities $F \subseteq X$ and clients $C \subseteq X$, equipped with $\gamma$ client weight/color functions $w_1, \dots, w_\gamma : C \to \mathbb{Z}_{\ge 0}$ (or color classes) with target coverage thresholds $\kappa_1, \dots, \kappa_\gamma$, and let $\mathcal{F} \subseteq 2^F$ be a down-closed family of feasible facility subsets. The **$\gamma$-Colorful $\mathcal{F}$-Supplier** problem asks for a feasible facility set $S \in \mathcal{F}$ of minimum radius $R$ such that the clients within distance $R$ of $S$ satisfy $\sum_{c \in B_d(S, R)} w_\ell(c) \ge \kappa_\ell$ for all $\ell \in \{1, \dots, \gamma\}$. (When $\gamma = O(1)$ is a constant, polynomial-time $n^{g(\gamma)}$-algorithms are admissible; for unbounded $\gamma = \omega(\log |C \cup F|)$, no $O(1)$-approximation exists under the Exponential Time Hypothesis.)

Anegg, Koch, and Zenklusen (`arXiv:2207.02609`) gave a general reduction framework yielding $O(2^\gamma)$-approximation algorithms whenever $\gamma = O(1)$ and an auxiliary $\mathcal{F}$-covering subproblem can be solved efficiently, including randomized $O(2^\gamma)$-approximation for **$\gamma$-Colorful Linear-Matroid Supplier** and initial $O(2^\gamma)$ (subsequently improved to $7$-)approximation for $\gamma$-Colorful Knapsack Supplier.

**Open Problem (`arXiv:2207.02609`, Section 1):** For $\gamma$-Colorful $\mathcal{F}$-Supplier problems (with $\gamma = O(1)$, and in particular for $\gamma$-Colorful Linear-Matroid Supplier and general down-closed constraint families $\mathcal{F}$), does there always exist a constant-factor approximation whose approximation ratio is **independent of the number of colors $\gamma$**, and in which settings is a dependence on $\gamma$ necessary?

## Known

From the source abstract (arXiv:2207.02609):

> "Fair clustering enjoyed a surge of interest recently."


- When $\mathcal{F}$ is a uniform matroid ($\gamma$-Colorful $k$-Supplier), the technique of Jia, Sheth, and Svensson (`[JSS21]`, extended to weighted suppliers in `arXiv:2207.02609` Section 1) already achieves a **$3$-approximation** independent of $\gamma$ (for $\gamma = O(1)$), matching the $3 - \varepsilon$ $\mathrm{NP}$-hardness lower bound of Chaudhury et al. (`[CKMN01]`).
- For **$\gamma$-Colorful Knapsack Supplier** ($\gamma = O(1)$), Anegg, Koch, and Zenklusen (`arXiv:2207.02609`, Theorem 6) eliminated the exponential $2^\gamma$ factor from Theorem 3, achieving a **$7$-approximation** independent of $\gamma$.
- For **$\gamma$-Colorful Matroid Supplier** over explicitly represented linear matroids ($\gamma = O(1)$), `arXiv:2207.02609` Theorem 4 gives a randomized $O(2^\gamma)$-approximation relying on Exact Weight Basis (XWB). Moreover, `arXiv:2207.02609` Section 1 (observing from `[JSS21]`) notes that even deciding radius-$0$ for $2$-Colorful Matroid Supplier reduces back to solving XWB (whose derandomization on linear matroids is a long-standing open problem). Eliminating the $2^\gamma$ dependence for linear-matroid supplier—and classifying when $\gamma$-dependence is unavoidable across down-closed $\mathcal{F}$—remains open.
- For Colorful Priority $k$-Supplier with $c$ colors, Chekuri and Song (`arXiv:2406.14984`, 2024) give a $17$-pseudo-approximation using $k + 2c - 1$ centers (and a randomized $7$-approximation for $c=2$), leaving $\gamma$-independent true approximations under general down-closed constraints $\mathcal{F}$ (such as linear matroids) open.

## Sources

- Georg Anegg, Laura Vargas Koch, and Rico Zenklusen, "Techniques for Generalized Colorful $k$-Center Problems", ESA 2022 (LIPIcs Vol. 244, pp. 7:1–7:19), [arXiv:2207.02609](https://arxiv.org/abs/2207.02609), Jul 6, 2022, Sections 1–3.
- Chandra Chekuri and Junkai Song, "Colorful Priority $k$-Supplier", [arXiv:2406.14984](https://arxiv.org/abs/2406.14984), Jun 21, 2024.
