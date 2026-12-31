# Parameterized $(1-\varepsilon)$-Approximation Schemes for $d$-Budgeted $\ell$-Matchoid Maximization ($d$-BM)

## Question

For a fixed constant $d \ge 2$, does the $d$-budgeted $\ell$-matchoid maximization problem ($d$-$\mathrm{BM}$) admit a $(1 - \varepsilon)$-approximation algorithm running in time $O(f(k + \ell) \cdot n^{g(\varepsilon)})$ for some computable functions $f$ and $g$, where $n$ is the ground-set size, $k$ is the target solution cardinality, and each matroid of the $\ell$-matchoid is given via a membership oracle?

## Known

- Doron-Arad, Kulik, and Shachnai (IPEC 2023) introduced the parameterized study of budgeted $\ell$-matchoid maximization ($\mathrm{BM}$, corresponding to $d = 1$), where one seeks an independent set $S \in \mathcal{M}_k$ of cardinality at most $k$ (or exact $k$ under solution-size parameterization) maximizing profit $p(S)$ subject to cost $c(S) \le B$.
- They showed $\mathrm{BM}$ is $\mathrm{W}[1]$-hard parameterized by $k$ even on a trivial matroid (cardinality-constrained knapsack) and gave an $\mathrm{FPAS}$ (running in $O(f(k, \ell, \varepsilon) \cdot n^{O(1)})$ time) for $1$-budgeted $\mathrm{BM}$ using representative sets.
- For multi-dimensional budgets ($d \ge 2$, generalizing $d$-dimensional knapsack $d$-$\mathrm{KP}$), $\mathrm{PTAS}$s are known when the matchoid is a single matroid, a matroid intersection, or a matching constraint, whereas Kulik and Shachnai (2010) ruled out an $\mathrm{EPTAS}$ (and thus likely an $\mathrm{FPAS}$) even for $d$-$\mathrm{KP}$.
- Whether general $d$-$\mathrm{BM}$ admits an $\mathrm{XP}$-style $(1 - \varepsilon)$-approximation in time $O(f(k + \ell) \cdot n^{g(\varepsilon)})$ remains open (IPEC 2023, Section 6 Discussion, p. 13:15).

In the primary source ([arXiv:2307.04173](https://arxiv.org/abs/2307.04173)), the authors state verbatim: "We study budgeted variants of well known maximization problems with multiple matroid constraints."

## Sources

- Ilan Doron-Arad, Ariel Kulik, and Hadas Shachnai, "Budgeted Matroid Maximization: a Parameterized Viewpoint", *18th International Symposium on Parameterized and Exact Computation (IPEC 2023)*, LIPIcs Vol. 285, Article 13, pp. 13:1–13:17 (`10.4230/LIPIcs.IPEC.2023.13`), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol285-ipec2023/LIPIcs.IPEC.2023.13/LIPIcs.IPEC.2023.13.pdf) and [`arXiv:2307.04173v1`](https://arxiv.org/abs/2307.04173).
