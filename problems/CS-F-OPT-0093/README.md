# Asymptotic Phase Thresholds for Shots-to-Approximate-Solution Scaling in Neutral-Atom Quantum Optimization

## Question

Consider solving maximum independent set (MIS) on geometric unit-disk graphs $G_N$ of $N$ vertices using a programmable Rydberg-atom quantum optimizer producing bitstring samples from a degeneracy-weighted shell distribution parameterized by inverse-temperature parameter $\beta$, evaluated by the shots-to-approximate-solution metric $\mathrm{STS}(r; N, \beta)$ defined as the number of measurement shots required to observe at least one feasible independent set of approximation ratio at least $r \in (0, 1]$ with constant success probability $p_0$ (Jung and Ahn, arXiv:2608.12858v1). Empirical measurements up to $N = 125$ atoms reveal exponential scaling of $\mathrm{STS}(r; N, \beta)$ as $r \to 1$ contrasted with $O(1)$ constant-shot scaling for relaxed ratios $r$. Establish rigorous asymptotic complexity thresholds as $N \to \infty$: (1) determine the critical approximation-ratio threshold $r_c(\beta, \mathcal{G})$ (as a function of shell concentration $\beta$ and unit-disk graph family $\mathcal{G}$) separating the $O(1)$ or $\mathrm{poly}(N)$ shot regime from the $\exp(\Omega(N^{\gamma}))$ shot regime; and (2) prove whether neutral-atom quantum sampling with bounded coherence time achieves a strict asymptotic advantage in $\mathrm{STS}(r; N, \beta)$ over polynomial-time classical local-search or PTAS heuristics for any $r > r_c$.

## Known

Evaluating near-term neutral-atom quantum optimizers solely by exact ground-state time-to-solution obscures practical approximation regimes where classical postprocessing and relaxed ratios dominate. Jung and Ahn (arXiv:2608.12858v1, Aug 2026) introduce the $\mathrm{STS}(r)$ metric on Rydberg arrays up to 125 sites, leaving rigorous large-$N$ phase thresholds and quantum-versus-classical approximation separation open.

## Sources

- [Shots-to-Approximate-Solution Scaling in Neutral-Atom Quantum Optimization (arXiv:2608.12858)](https://arxiv.org/abs/2608.12858)
