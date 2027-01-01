# Optimal Nominal Vacuum-Amplitude Design Point and Convergence-Rate Characterization for Multi-Stage Spatial-Superposition Entanglement Forwarding Under Heterogeneous Depolarizing Noise

## Question

Let $\mathcal{D}$ be a probability distribution supported on $[p_{\min}, p_{\max}] \subseteq (0, 1)$ with finite mean $\mu = \mathbb{E}_{p \sim \mathcal{D}}[p]$ and variance $\sigma^2 = \mathrm{Var}_{p \sim \mathcal{D}}(p)$. For $n \ge 1$ independent forwarding stages with per-stage depolarizing parameters $p_1, \dots, p_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{D}$ and a fixed nominal design point $p_0 \in (0, 1)$ determining the stage-invariant vacuum-amplitude Kraus map $\mathcal{E}_{p_0, p_j}$ and control-qubit measurement outcomes $m_j \in \{+, -\}$:
- Let $\rho_n(p_0; \mathbf{p}, \mathbf{m})$ denote the conditional post-measurement two-qubit state after $n$ stages given noise vector $\mathbf{p} = (p_1, \dots, p_n)$ and control-measurement record $\mathbf{m} = (m_1, \dots, m_n)$,
- Let $P_n(\mathbf{m} \mid p_0, \mathbf{p})$ be its occurrence probability, and
- Let $\bar{E}_n(p_0; \mathcal{D}) := \mathbb{E}_{\mathbf{p} \sim \mathcal{D}^n} \left[ \sum_{\mathbf{m} \in \{+,-\}^n} P_n(\mathbf{m} \mid p_0, \mathbf{p}) \, E_F(\rho_n(p_0; \mathbf{p}, \mathbf{m})) \right]$ be the expected entanglement of formation (or expected Bell-state fidelity $\max_{\pm} \langle \Phi^{\pm} | \rho_n | \Phi^{\pm} \rangle$).

**Open Problem.**
1. **Exact Characterization of the Optimal Nominal Design Point $p_0^*(\mathcal{D}, n)$:** Determine whether $p_0^*(\mathcal{D}, n) := \arg\max_{p_0 \in (0, 1)} \bar{E}_n(p_0; \mathcal{D})$ equals the distribution mean $\mu = \mathbb{E}[p]$ for all symmetric distributions $\mathcal{D}$ (and in particular whether $p_0^* = 1/2$ is exact for $\mathcal{D} = \mathrm{Uniform}(0, 1)$ for every $n \ge 1$), and derive the exact closed-form or asymptotic expression for $p_0^*(\mathcal{D}, n)$ for general asymmetric distributions $\mathcal{D}$ as $n \to \infty$.
2. **Exact Convergence Rate and Control-Record Separation:** Establish tight upper and lower bounds on the convergence rate $1 - \bar{E}_n(p_0^*; \mathcal{D})$ as a function of $(n, \mu, \sigma^2)$, together with the exact decision threshold on the fraction of $|+\rangle$ versus $|-\rangle$ control outcomes that minimizes Bell-state ($|\Phi^+\rangle$ vs. $|\Phi^-\rangle$) misidentification probability.

## Known

In entanglement routing for heterogeneous quantum networks, Pellitteri et al. (2026) introduce spatial-superposition forwarding as a data-plane primitive that propagates an initially separable two-qubit state $|00\rangle\langle 00|$ through $n$ noisy forwarding stages over correlated depolarizing channels without requiring full repeater swaps at every hop. Each stage $j \in \{1, \dots, n\}$ has an actual depolarizing parameter $p_j \in (0, 1)$, while the vacuum amplitudes of the spatial-superposition interferometers are fixed once according to a single nominal design point $p_0 \in (0, 1)$ rather than re-optimized per stage.

When all stages share a fixed parameter $p$ and the control-measurement record is all-$|+\rangle$, Proposition 1 of Pellitteri et al. proves convergence toward a maximally entangled Bell state ($|\Phi^+\rangle\langle\Phi^+|$ or $|\Phi^-\rangle\langle\Phi^-|$). Under heterogeneous random per-stage noise $p_1, \dots, p_n \sim \mathcal{D}$ (e.g., $\mathrm{Uniform}(0, 1)$ with mean $1/2$), numerical simulations show that choosing the nominal design point $p_0 = 1/2$ achieves markedly stronger entanglement generation than other fixed choices of $p_0$, but an analytical characterization of the optimal nominal design point $p_0^*(\mathcal{D})$ as a function of the noise distribution $\mathcal{D}$ and stage count $n$ remains open.

- **Non-Linearity of Conditional Kraus Composition:** Because the post-measurement normalization $P_n(\mathbf{m} \mid p_0, \mathbf{p})$ couples all $n$ random parameters $p_1, \dots, p_n$ multiplicatively, Jensen's inequality does not directly reduce $\mathbb{E}_{\mathbf{p}}$ to the mean parameter $\mu$.
- **Degenerate Guards:** Require $p_0 \in (0, 1)$, $\mathrm{supp}(\mathcal{D}) \subseteq (0, 1)$, and $n \ge 1$ so all conditional probabilities $P_n(\mathbf{m} \mid p_0, \mathbf{p})$ are strictly positive and division by zero cannot occur.

Primary source open-problem statement: "The stronger performance of the p0 = 1/2 design may be due to the fact that the uniformly distributed per-stage parameters have a mean of p = 1/2, but a full characterization is left to future work."

## Sources

- [Spatial Superposition as a Forwarding Primitive for Entanglement Routing (arXiv:2612.24437)](https://arxiv.org/abs/2612.24437)
