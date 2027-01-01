# Tight Asymptotic Scaling and Composite-Dimension / Higher-Distance Zero-Sum Characterizations of Conference Key Capacity for Quantum MDS Stabilizer Projectors

## Question

Let $n \ge 3$ be the number of terminals and $d \ge 2$ be the local Hilbert-space dimension of each terminal (so $\mathcal{H} = (\mathbb{C}^d)^{\otimes n}$). Let $C_{\mathrm{CK}}(\rho)$ denote the asymptotic LOCC conference key capacity (in secret bits per copy of $\rho$).

1. **Tight Scaling in $n$ for Prime-Dimension Distance-Two MDS Stabilizer Projectors:**
   Let $p$ be prime and $w \in (\mathbb{F}_p^\times)^n$ be a weight vector defining a pure distance-two quantum MDS stabilizer projector $\rho_w$ with $C_{\mathrm{CK}}(\rho_w) > 0$ (i.e., $w$ admits no proper zero-sum subset splitting $\{1, \dots, n\}$ into a separable bipartition). Determine the tight asymptotic scaling of
   $$
   c_{\min}(n, p) := \min_{\substack{w \in (\mathbb{F}_p^\times)^n \\ C_{\mathrm{CK}}(\rho_w) > 0}} \frac{C_{\mathrm{CK}}(\rho_w)}{\log_2 p}
   $$
   as $n \to \infty$. In particular, does $c_{\min}(n, p)$ decay exponentially in $n$ (matching the $2^{2-n}$ local-protocol lower bound up to the base of the exponent), or do multi-copy collective LOCC distillation protocols achieve $c_{\min}(n, p) = \Omega(n^{-\gamma})$ for some universal constant $\gamma > 0$?

2. **Composite Local Dimensions and Higher-Distance Stabilizer Projectors:**
   (a) For composite local dimension $d = \prod_i p_i^{e_i}$ (where $\mathbb{Z}_d$ is not a field and contains zero divisors), determine necessary and sufficient algebraic conditions on the stabilizer weight matrix over $\mathbb{Z}_d$ for $C_{\mathrm{CK}}(\rho) > 0$ and for $k$-source superactivation of $\bigotimes_{j=1}^k \rho_j$.
   (b) For pure prime-dimension quantum stabilizer codes $[[n, k_Q, d_Q]]_p$ with minimum distance $d_Q \ge 3$ ($k_Q \ge 1$), characterize when the normalized code projector $\rho = \Pi / p^{k_Q}$ has strictly positive conference key capacity $C_{\mathrm{CK}}(\rho) > 0$ in terms of the zero-sum / linear-dependence matroid structure of its stabilizer generators.

## Known

Quantum conference key agreement (CKA) distills a shared secret key among $n \ge 3$ mutually trusting parties from copies of an $n$-partite quantum state $\rho$ using local operations and classical communication (LOCC). Alabi and Varshney (2026) resolve two conjectures of Makuta, Kuzaka, and Augusiak by connecting conference key distillation from normalized projectors $\rho_w$ of pure distance-two quantum maximum distance separable (MDS) stabilizer codes of **prime** local dimension $p$ to zero-sum combinatorics over $\mathbb{F}_p$.

Specifically, for a single pure distance-two MDS stabilizer projector $\rho_w$ defined by a non-zero weight vector $w \in (\mathbb{F}_p^\times)^n$, they characterize when its conference key capacity $C_{\mathrm{CK}}(\rho_w)$ is strictly positive via the absence of proper zero-sum subsets of $w$, construct an explicit local GHZ distillation protocol achieving $C_{\mathrm{CK}}(\rho_w) \ge 2^{2-n} \log_2 p$ (improved from $p^{2-n}$), and derive an exact activation criterion for tensor products $\bigotimes_{j=1}^k \rho_{w^{(j)}}$ governed by commutation rank over $\mathbb{F}_p$. However, two fundamental mathematical problems remain completely open: (1) the exponential gap in $n$ between the achievable lower bound $2^{2-n} \log_2 p$ and the information-theoretic upper bound $\le \log_2 p$, and (2) extending the zero-sum / commutation-rank characterization beyond prime local dimensions $p$ and distance $d_Q = 2$.

- **Beyond Background Paper:** Alabi and Varshney (2026) prove the zero-sum criterion and $2^{2-n}$ lower bound strictly for prime $p$ and distance $d_Q = 2$, leaving both the asymptotic $n$-dependence of $c_{\min}(n, p)$ and all composite-$d$ / $d_Q \ge 3$ generalizations open.
- **Degenerate Guards:** Require $n \ge 3$ (conference key requires at least three parties), $p \ge 2$ prime for Part 1, $d \ge 2$ for Part 2(a), and $1 \le k_Q < n$, $d_Q \ge 3$ for Part 2(b) so the code space is non-trivial and normalized projectors are well-defined.

## Sources

- [A Zero-Sum Characterization of Conference Key Distillation from Stabilizer Codes (arXiv:2612.51143)](https://arxiv.org/abs/2612.51143)
