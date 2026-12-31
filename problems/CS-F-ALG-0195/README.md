# Constant-Ratio Approximation for Group GAP with Group Sizes Above m/2

## Question

In the $\mathrm{Group\ GAP}$ problem, we are given $n$ items partitioned into $L$ groups $G_1, \dots, G_L$ and $m$ uniform unit-capacity bins. Each item $i \in [n]$ has size $s_i > 0$ and profit $p_{i,j} \ge 0$ when assigned to bin $j \in [m]$. A group $G_\ell$ is *satisfied* if every item in $G_\ell$ is assigned to some bin, and the objective is to find a feasible bin packing $(U_1, \dots, U_m)$ ($\sum_{i \in U_j} s_i \le 1$ for each $j$) maximizing the total profit $\sum_{j=1}^m \sum_{i \in U_j \cap I(G_s)} p_{i,j}$ earned from satisfied groups.

Does there exist a polynomial-time constant-factor approximation algorithm for $\mathrm{Group\ GAP}$ instances in which group sizes satisfy $\sum_{i \in G_\ell} s_i \le \frac{m}{2}(1 + \varepsilon)$ for some $\varepsilon > 0$ (specifically in the gap $\frac{1}{2} < \delta \le \frac{2}{3}$, where $\delta = \frac{1+\varepsilon}{2}$)?

## Known

- **Hardness beyond $\frac{2}{3}m$ (Chen and Zhang, STACS 2016):** Even in the special case of Group Multiple Knapsack ($\mathrm{GMKP}(\delta)$), where item profits are identical across bins and every group has total size at most $\delta m$, no polynomial-time constant-factor approximation exists for $\delta > \frac{2}{3}$ unless $\mathrm{P} = \mathrm{NP}$ (and no $(\frac{1}{2}+\eta)$-approximation exists for $\frac{1}{3} < \delta \le \frac{2}{3}$). Thus, unrestricted $\mathrm{Group\ GAP}$ cannot be approximated within any constant factor under $\mathrm{P} \neq \mathrm{NP}$.
- **$\frac{1}{6}$-approximation up to $\frac{m}{2}$ (Kulik, Sarpatwar, Schieber, and Shachnai, ESA 2019, Theorem 5):** Using a bipartite-matching LP relaxation yielding a monotone submodular group objective $\psi$ paired with a $\frac{1}{3}$-approximation for submodular maximization under a knapsack constraint using at most half the capacity (Theorem 2) and an overflow-resolution rounding step (Theorems 3–4), the authors obtain a $\frac{1}{6}$-approximation for $\mathrm{Group\ GAP}$ whenever every group satisfies $\sum_{i \in G_\ell} s_i \le \frac{m}{2}$ (and conjecture ratio approaching $1 - e^{-1/2}$ when item sizes are at most $\delta \to 0$).
- **Exact barrier above $\frac{m}{2}$:** As noted in Section 6, when group sizes can reach $\frac{m}{2}(1 + \varepsilon)$ for $\varepsilon > 0$, *no* collection of groups of total size $\le m/2$ may capture a constant fraction of $\mathrm{OPT}$ (a single group of size $\frac{m}{2}(1+\varepsilon)$ cannot fit in the reserved $m/2$ budget), breaking the reserved-capacity framework while leaving the interval $(\frac{m}{2}, \frac{2}{3}m]$ completely open.
- **Lean 4 formalization note:** Staged prose-only; Batch `Domain6_TheoryCS.lean` used an unconstrained `inOpenSubclass` predicate, allowed bin-dependent item sizes, and omitted both the group partition / satisfied-group profit objective and the $\frac{m}{2}(1+\varepsilon)$ group-size bound.

In the primary source ([arXiv:1907.01745](https://arxiv.org/abs/1907.01745)), the authors state verbatim: "We study a variant of the \emph{generalized assignment problem} ({\sf GAP}) with group constraints."

## Sources

- Ariel Kulik, Kanthi Sarpatwar, Baruch Schieber, and Hadas Shachnai, *Generalized Assignment via Submodular Optimization with Reserved Capacity*, 27th Annual European Symposium on Algorithms (ESA 2019), LIPIcs Vol. 144, Article 69, pp. 69:1–69:15, Theorems 1–5 & Section 6: https://drops.dagstuhl.de/storage/00lipics/lipics-vol144-esa2019/LIPIcs.ESA.2019.69/LIPIcs.ESA.2019.69.pdf
- ArXiv full version: https://arxiv.org/abs/1907.01745
- Lin Chen and Guochuan Zhang, *Packing Groups of Items into Multiple Knapsacks*, STACS 2016, LIPIcs Vol. 47, Article 28, pp. 28:1–28:13.
