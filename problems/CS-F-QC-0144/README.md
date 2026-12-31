# Marginal-Order Characterization of Quartic Quantum Speedups in Generalized Stochastic Block Models

## Question

Consider generalized stochastic block models (GSBMs) on $n$ vertices divided into $k$ hidden communities with $p$-uniform hypergraph observations whose connection tensor depends on vertex labels via a symmetric function $f$. Let the **marginal order** $p_*$ be the smallest positive integer $p$ for which the $p$-th order characteristic tensor $T^{(p)}$ is nonzero—equivalently, all lower-order conditional expectations vanish:
$$\mathbb{E}[f(a) \mid a_1, \dots, a_r] = 0 \qquad \forall r < p_*.$$

When $p_* \ge 3$ (the Kikuchi / tensor-PCA regime where lower-order marginals vanish), does the marginal order $p_*$ characterize when quantized Kikuchi spectral algorithms achieve a genuine **quartic** (fourth-power) quantum speedup over the best classical low-coordinate-degree / Kikuchi-type algorithms for weak recovery of the planted communities?

## Known

From the source abstract (arXiv:2510.08494):

> "Community detection is a foundational problem in data science."


Schmidhuber and Zlokapa (*Quartic quantum speedups for community detection*, arXiv:2510.08494, 2025, QIP 2026 program following Hastings 2020 and Schmidhuber–Marwaha–Harrow–Basso 2025) introduced the $p$-marginal hypergraph stochastic block model (HSBM; Definition 2) with interaction kernel
$$f(a_1, \dots, a_p) = \sum_{i=1}^k \prod_{j=1}^p \left(\mathbf{1}_{a_j = i} - \frac{1}{k}\right),$$
parameters $0 < \theta_0 < 1/2$ and $0 < \epsilon < \theta_0$, satisfying the zero lower-order conditional marginal property $\mathbb{E}[f(a) \mid a_1, \dots, a_r] = 0$ for all $r < p$ (Equation 3; see also Remark 7, Theorems 4–6, Theorem 19, Theorem 22, and Section 6). They proved that for even $p \ge 4$, quantum algorithms via quantized Kikuchi matrices achieve a quartic speedup matching Kunisky's low-coordinate-degree framework (Kun24) lower bounds.

In Appendix B.1, they extend the framework to general GSBMs (Definition 36, Assumption 37) via characteristic tensors $T^{(p)}$ (Definition 38) and marginal order $p_*$ (Definition 40, Equations 96–97), establishing classical low-coordinate-degree hardness (Theorem 41 via Kun24 Theorem 1.13) and analyzing $p_*$-marginal Bernoulli GSBMs (Definition 42, Lemma 43). Fully characterizing quartic quantum speedups across general GSBMs of marginal order $p_* \ge 3$ (including odd $p_*$ and general kernel structures beyond the even-$p$ HSBM construction) remains open.

## Mathematical Formulation

Unformalized (prose-only). Formalizing this problem faithfully requires quantum singular value transformation (QSVT) / quantum phase estimation (QPE) Hamiltonian norm estimation bounds together with planted GSBM probability-measure contiguity and low-coordinate-degree (`Kun24`) classical lower bounds, machinery that is currently absent from Mathlib; the original batch submission's formalization reduced the statement to a tautology and was therefore rejected in favor of a faithful prose-only import.

## Sources

- [Quartic quantum speedups for community detection (Schmidhuber and Zlokapa, 2025)](https://arxiv.org/abs/2510.08494)
