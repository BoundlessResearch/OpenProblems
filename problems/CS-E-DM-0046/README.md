# Optimal Parameterized Approximation Dependence for High-Dimensional Euclidean Probabilistic k-Center

## Question

**Original Open Question (Path B)**:
1. Determine the optimal parameterized function $f(k, \varepsilon)$ for a $(1+\varepsilon)$-approximation scheme running in $f(k, \varepsilon) \cdot \tilde{O}(nzd)$ time (or $f(k, \varepsilon) \cdot \mathrm{poly}(n, z, d)$ time) for unassigned Euclidean probabilistic $k$-center in arbitrary dimension $d$: specifically, can the $2^{\tilde{O}(k^{4}/\varepsilon^{6})}$ dependence of `arXiv:2612.32983v1` **Theorem 2** be improved to $2^{\tilde{O}(k/\varepsilon)}$ (matching the deterministic Badoiu-Clarkson barrier) or $2^{\tilde{O}(k/\varepsilon^{2})}$, or does the Exponential Time Hypothesis (ETH) force a strictly larger polynomial exponent $2^{\Omega((k/\varepsilon)^{c})}$ ($c > 1$) due to the interaction between non-convex Voronoi routing and sparse-cluster masking?
2. Determine whether a $(1+\varepsilon)$-approximation running in $f(k, \varepsilon) \cdot \mathrm{poly}(n, z, d)$ time (avoiding exponential dependence on $d$) exists for the **assigned** Euclidean probabilistic $k$-center model, or whether a deterministic (derandomized) $(1+\varepsilon)$-approximation in $f(k, \varepsilon) \cdot \mathrm{poly}(n, z, d)$ time exists for the unassigned model.

## Known

**Primary Source Anchor**: Jochem Gelten, Morteza Monemizadeh, Noela Muller (Eindhoven University of Technology), and Alexander Munteanu (TU Dortmund University), *A Linear-Time Approximation Scheme for Probabilistic $k$-Center in High Dimensions*, `arXiv:2612.32983v1 [cs.DS]`, December 20, 2026 (`https://arxiv.org/html/2612.32983v1`).

**Technical Context and Formal Statement**:
Let $\mathcal{D} = (D_{1}, \dots, D_{n})$ be $n$ independent discrete probability distributions over $\mathbb{R}^{d} \cup \{\bot\}$, where each $D_{i}$ is supported on the null state $\bot$ and at most $z$ points in $\mathbb{R}^{d}$. In the **unassigned** Euclidean probabilistic $k$-center problem, the objective is to select $k$ centers $C = (c_{1}, \dots, c_{k}) \in (\mathbb{R}^{d})^{k}$ minimizing the expected maximum distance
$$g_{\mathcal{D}}(C) = \mathbb{E}_{\mathbf{R} \sim \mathcal{D}}\!\left[\max_{i \in [n]} \min_{\ell \in [k]} \mathrm{dist}(\mathbf{R}_{i}, c_{\ell})\right],$$
where $\mathrm{dist}(\cdot, \cdot)$ is the Euclidean norm and $\mathrm{dist}(\bot, c) = 0$. In the **assigned** variant, each distribution $D_{i}$ must be pre-assigned to a single center $c_{\phi(i)}$ before realization, minimizing $\mathbb{E}_{\mathbf{R} \sim \mathcal{D}}[\max_{i \in [n]} \mathrm{dist}(\mathbf{R}_{i}, c_{\phi(i)})]$.

In `arXiv:2612.32983v1`, Gelten, Monemizadeh, Muller, and Munteanu prove **Theorem 2**: the first $(1+\varepsilon)$-approximation scheme (LTAS) for unassigned Euclidean probabilistic $k$-center in arbitrary dimension $d$ (with failure probability $\delta \in (0, 1)$), running in time
$$2^{\tilde{O}(k^{4}/\varepsilon^{6})} \cdot \tilde{O}\bigl(nzd \cdot \log(2/\delta)\bigr).$$
Their algorithm combines a global-sparse reduction to weighted $k$-median (**Lemmas 5 and 7**), a dense/sparse optimal Voronoi partition $D^{*} = \{\ell : \pi_{\ell} \ge \varepsilon_{0}^{2}/k\}$ (**Lemmas 8 and 9**), Gonzalez initialization (**Lemma 10**), oracle-routed projected pseudo-subgradient descent with top-$M$ sparse-masking inspection over $T = \lceil 2304 k^{4}/\varepsilon_{0}^{6} \rceil$ steps (**Lemmas 11 and 12**), and distance-pruned weighted median completion via strong $k$-median coresets (**Lemmas 13, 14, and 17; Proposition 16**).

This creates a sharp parameterized-complexity gap relative to known high-dimensional benchmarks (**Section 1, Table 1**): for deterministic Euclidean $k$-center ($z = 1$, $p_{i1} = 1$), Badoiu and Clarkson (2003) achieve a $(1+\varepsilon)$-approximation in $2^{O((k\log k)/\varepsilon)} dn$ time; for $k = 1$ (probabilistic smallest enclosing ball), Krivosija and Munteanu (SoCG 2019) achieve $\tilde{O}(nzd\varepsilon^{-3} + nd\varepsilon^{-4})$ time (polynomial in $1/\varepsilon$). By contrast, **Theorem 2** branches over $T = \Theta(k^{4}/\varepsilon^{6})$ oracle-routed pseudo-subgradient steps, incurring $2^{\tilde{O}(k^{4}/\varepsilon^{6})}$ dependence, and no $(1+\varepsilon)$-approximation without exponential dependence on $d$ is known for the assigned model (where only $3+\varepsilon$ and $4$ approximations are known in high dimensions) or for derandomized unassigned probabilistic $k$-center.

## Sources

- [A Linear-Time Approximation Scheme for Probabilistic $k$-Center in High Dimensions (arXiv:2612.32983)](https://arxiv.org/abs/2612.32983)
