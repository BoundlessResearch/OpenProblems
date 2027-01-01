# Computational Selection-Transfer Risk and Sample Complexity of Zero-Knowledge PAC Auditing Under Polynomial-Time Selectors and Dependent Samples

## Question

Fix a loss function $\ell : \mathcal{W} \times \mathcal{Z} \to [0, 1]$, empirical loss $\hat{L}_S(w) = \frac{1}{m} \sum_{i=1}^m \ell(w, Z_i)$, and population loss $L_D(w) = \mathbb{E}_{Z \sim D}[\ell(w, Z)]$. Consider two fundamental extensions of the ZK-PAC auditing framework in arXiv:2612.47658:

1. **Polynomial-Time Selectors ($\mathcal{K}_{\mathrm{poly}}$):** Let $\lambda$ be the cryptographic security parameter and let $\mathcal{K}_{\mathrm{poly}}(\lambda, \mathcal{H})$ denote the class of randomized selectors $K(\cdot \mid S)$ computable by probabilistic polynomial-time (PPT) Turing machines running in time $\mathrm{poly}(\lambda, m)$ that output a witness $W \in \mathcal{H}$ along with a computationally sound zero-knowledge proof of $\hat{L}_S(W) \le \tau$ (with soundness error $\kappa(\lambda) = \mathrm{negl}(\lambda)$). Define the computational selection-transfer risk
$$\Gamma_m^{+\mathrm{comp}}(\epsilon; \mathcal{H}, \lambda) = \sup_{D,\, K \in \mathcal{K}_{\mathrm{poly}}(\lambda, \mathcal{H})} \Pr_{S \sim D^m,\, W \sim K(\cdot \mid S)}\!\left[L_D(W) - \hat{L}_S(W) > \epsilon\right].$$

2. **Dependent Audit Samples ($\mathcal{D}_{\beta}$):** Replace the i.i.d. source assumption $S \sim D^m$ with a stationary $\beta$-mixing (or ergodic Markov) source family $\mathcal{D}_{\beta}$ whose mixing coefficients satisfy $\beta(k) \le C \rho^k$ (for $\rho \in (0, 1)$) or polynomial decay $\beta(k) \le C k^{-r}$, together with a metered $q$-round adaptive audit channel releasing at most $b$ total semantic bits across rounds.

**Open Questions:**
1. **Computational vs. Information-Theoretic Separation:** Under standard cryptographic assumptions (e.g., one-way functions, LWE, or collision-resistant hash functions), does there exist a natural hypothesis class $\mathcal{H}$ with infinite VC dimension (or large VC dimension $d \gg m$) for which $\Gamma_m^{+\mathrm{comp}}(\epsilon; \mathcal{H}, \lambda) \le \delta$ holds with sample complexity $m = \mathrm{poly}(1/\epsilon, \log(1/\delta), \lambda)$, strictly separating computational ZK-PAC auditing from the information-theoretic Glivenko-Cantelli barrier of Theorem 2 in arXiv:2612.47658? Conversely, for which classes $\mathcal{H}$ is computational selection-transfer risk tight with the information-theoretic risk?
2. **Tight Sample Complexity Under Dependent Samples and Adaptive Reuse:** Determine the exact minimax sample complexity $m^*(\epsilon, \delta, b, \beta)$ for $b$-bit metered ZK-PAC auditing over $\beta$-mixing sources $\mathcal{D}_{\beta}$, and characterize the sharp phase transition in the mixing rate $\beta(k)$ beyond which ledger-enforced precommitment fails to achieve exponential tail decay in $m$.

## Known

Zero-knowledge machine learning (ZKML) proofs allow a model owner to prove that a private committed model $W$ achieves an empirical loss $\hat{L}_S(W) \le \tau$ on a private committed test sample $S = (Z_1, \dots, Z_m)$ without disclosing either $W$ or $S$. In *ZK-PAC Auditing* (arXiv:2612.47658), Tyler Cody demonstrates that cryptographic validity does not imply population validity: an adversarial prover may select $W$ after inspecting the hidden sample $S$, and zero knowledge conceals that dependence from the verifier.

Cody characterizes empirical-only ZK-PAC auditing through the **selection-transfer risk**
$$\Gamma_m(\hat{R}, R; \mathcal{D}, \mathcal{K}) = \sup_{D \in \mathcal{D},\, K \in \mathcal{K}} \Pr_{S \sim D^m,\, W \sim K(\cdot \mid S)}\!\left[\hat{R}(S, W) = 1 \wedge R_D(W) = 0\right],$$
proving that for empirical-score upper certificates $\Gamma_m^+(\epsilon; \mathcal{K}_{\mathcal{H}})$ under unrestricted measurable selection $\mathcal{K}_{\mathcal{H}}$ and i.i.d. samples $S \sim D^m$, distribution-free ZK-PAC testability is equivalent to the one-sided uniform Glivenko-Cantelli property (and finite VC dimension for two-sided binary classes). However, as explicitly noted in Section VII (Limitations) of arXiv:2612.47658:
> "Extensions include polynomial-time selectors, dependent samples, privacy budgets, and concrete proving costs."

- **Primary Source Confirmation**: arXiv:2612.47658 (published 2026-12-30) proves only information-theoretic guarantees under i.i.d. authenticated sources and explicitly lists polynomial-time selectors and dependent samples as open extensions in Section VII.
- **Openness Check (through 2026-12-31)**: Neither interactive PAC verification (Goldwasser et al. ITCS 2021; Gur et al. STOC 2024; Mutreja-Shafer ToC 2026; Ngo-Kim 2026) nor adaptive data analysis resolves the exact computational-vs-information-theoretic separation for non-interactive ZK-PAC witness selectors with dependent audit streams.

## Sources

- [ZK-PAC Auditing: Learning-Theoretic Guarantees for Zero-Knowledge Model Evaluation (arXiv:2612.47658)](https://arxiv.org/abs/2612.47658)
