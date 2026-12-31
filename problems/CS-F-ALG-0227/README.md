# Epsilon-Independence of the Competitive Ratio for Online Euclidean Steiner Spanners

## Question

Consider a sequence of $n$ terminal points $(s_1, \dots, s_n)$ arriving online in $\mathbb{R}^d$ (for fixed dimension $d \ge 2$) under the Euclidean $L_2$ norm. At each step $i$, an online Steiner $(1 + \varepsilon)$-spanner algorithm maintains a Euclidean straight-line graph $G_i$ on $S_i = \{s_1, \dots, s_i\}$ together with auxiliary Steiner points (allowed to be inserted and used to subdivide existing edges, while edges cannot be deleted) such that shortest-path distances between every pair of terminals in $S_i$ are within a $(1 + \varepsilon)$ factor of their Euclidean distance. Its competitive ratio is $\sup_\sigma \mathrm{ALG}(\sigma)/\mathrm{OPT}(\sigma)$, measuring total edge weight against an offline minimum-weight Steiner $(1 + \varepsilon)$-spanner for $\sigma$.

In `LIPIcs.ESA.2021.16` (journal version `ACM Trans. Algorithms` 2025), Bhore and Tóth construct an online Euclidean Steiner $(1 + \varepsilon)$-spanner achieving competitive ratio $O(\varepsilon^{(1-d)/2} \log n)$, and prove that every online Euclidean spanner algorithm in $\mathbb{R}^d$ ($d \ge 2$) under $L_2$ must have competitive ratio $\Omega(f(n))$ with $\lim_{n \to \infty} f(n) = \infty$. Does the optimal competitive ratio of online Euclidean Steiner $(1 + \varepsilon)$-spanners necessarily depend on $\varepsilon$ (or can an online algorithm eliminate the $\varepsilon$-dependence entirely)?

**Open Problem (`LIPIcs.ESA.2021.16` / `arXiv:2107.00684v1`, Section 6 "Conclusions"):** *"It remains an open problem whether the competitive ratio depends on $\varepsilon$ for Euclidean Steiner spanners."*

## Known

From the source abstract (arXiv:2107.00684):

> "In this paper, we study the online Euclidean spanners problem for points in $\mathbb{R}^d$."


- Without Steiner points under $L_2$ in $\mathbb{R}^d$ ($d \ge 2$), the best known online $(1 + \varepsilon)$-spanner competitive ratio is $O(\varepsilon^{-(d+1)} \log n)$ (`ESA 2021`, later improved in $\mathbb{R}^2$ to $O(\varepsilon^{-3/2} \log \varepsilon^{-1} \log n)$ in `ESA 2022` / `SIAM J. Discrete Math. 2024`).
- Allowing Steiner points improves the upper bound on competitive ratio in terms of $\varepsilon$ exponentially from $\varepsilon^{-(d+1)}$ to $O(\varepsilon^{(1-d)/2} \log n)$ (`Theorem 6` in `arXiv:2107.00684v1`).
- In offline Euclidean Steiner $(1 + \varepsilon)$-spanners, tightness bounds exhibit polynomial dependence on $\varepsilon^{-1}$ (`Bhore & Tóth, SIAM J. Discrete Math. 2022`; `SoCG 2026`), whereas Theorem 7 in the online $L_2$ setting establishes only an $\varepsilon$-independent $\Omega(f(n)) \to \infty$ lower bound in $n$, leaving whether $\varepsilon$-dependence is unavoidable for online Euclidean Steiner spanners open through `ACM TALG 2025` and `SoCG 2026` (`arXiv:2602.17801v1`).

## Sources

- Sujoy Bhore and Csaba D. Tóth, "Online Euclidean Spanners", *29th Annual European Symposium on Algorithms (ESA 2021)*, LIPIcs Vol. 204, pp. 16:1–16:19, [doi:10.4230/LIPIcs.ESA.2021.16](https://doi.org/10.4230/LIPIcs.ESA.2021.16) ([arXiv:2107.00684v1](https://arxiv.org/abs/2107.00684)); journal version in *ACM Transactions on Algorithms*, Vol. 21(1), Article 5, pp. 5:1–5:22, 2025.
