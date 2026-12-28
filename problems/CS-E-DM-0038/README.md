# Polynomial-Time Exact Recovery in the Intermediate Regime of the Geometric Hidden Community Model

## Question

In the $d$-dimensional ($d \ge 2$) **Geometric Hidden Community Model (GHCM)** on a spatial Poisson point process of intensity $\lambda n$ over the $d$-dimensional torus $\mathbb{T}_n^d$ with community set $Z$, prior $\pi$, connection radius $r (\log n)^{1/d}$, and distance-dependent edge-weight probability distributions $\{P_{ab}(y)\}_{a,b \in Z}$ over a measurable mark space $(\mathbb{X}, \mathcal{F}, \mu)$:

Is polynomial-time exact recovery ($\lim_{n \to \infty} \mathbb{P}(\text{agreement}(\hat{\sigma}_n, \sigma^*_n) = 1) = 1$, up to prior- and kernel-preserving permutations $\Omega_{\pi,P}$) always achievable throughout the **intermediate regime** where the information-theoretic Chernoff–Hellinger (CH) divergence threshold holds:

$$\lambda \nu_d r^d \min_{a \neq b} D_+(P_a \| P_b) > 1$$

even when the witness-connectivity condition (Assumption 1 of Hoeneveld, Otto, and Sala) fails and without the global pairwise distinguishability or density-ratio assumptions of Gaudio and Jin (`arXiv:2601.17591`)?

## Known

- Gaudio and Jin (*Exact Recovery in the Geometric Hidden Community Model*, `arXiv:2601.17591v1`, January 2026, Theorem 1) establish that the CH divergence threshold $\lambda \nu_d r^d \min_{a \neq b} D_+(P_a \| P_b) > 1$ is information-theoretically necessary for exact recovery, and prove polynomial-time exact recovery down to this threshold under the stronger assumption that $P_{aw}(y) \neq P_{bw}(y)$ for all $a \neq b$, all $w \in Z$, and almost all $y \in [0,r]$.
- Hoeneveld, Otto, and Sala (*Discretization-free exact recovery in geometric community detection*, `arXiv:2609.01635v1`, August 2026) introduce a discretization-free propagation algorithm and prove polynomial-time exact recovery down to the CH threshold whenever three conditions hold: witness-interval connectivity (Assumption 1), initialization separation (Assumption 2), and bounded log-likelihood ratios (Assumption 3; removing Assumption 3 is noted as a separate open question in Section 6).
- When the CH threshold holds but witness connectivity (Assumption 1) fails—the *intermediate regime*—whether polynomial-time exact recovery is possible without the extra assumptions of Gaudio and Jin remains open (Section 6: *"Whether polynomial-time exact recovery is possible in this regime without the assumptions of [9] (= Gaudio and Jin, `arXiv:2601.17591`) remains open."*), and their experiments suggest the discretization-free algorithm itself succeeds beyond the region covered by current theory.

## Sources

- **Primary source:** Maarten Hoeneveld, Moritz Otto, and Raphaël Sala, *Discretization-free exact recovery in geometric community detection*, arXiv:2609.01635v1, August 2026, Section 6 ([arXiv:2609.01635](https://arxiv.org/abs/2609.01635)).
- **Background:** Julia Gaudio and Andrew Jin, *Exact Recovery in the Geometric Hidden Community Model*, arXiv:2601.17591v1, January 2026 ([arXiv:2601.17591](https://arxiv.org/abs/2601.17591)).
