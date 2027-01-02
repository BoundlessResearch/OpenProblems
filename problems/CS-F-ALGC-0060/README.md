# Sharp Sketch-Dimension Stability and Selective Orthogonalization Thresholds for Adaptive Sketched Rational Krylov Riccati and Sylvester Solvers

## Question

1. **Adaptive Sketch-Dimension and Stability Threshold for Sketched CARE**: For strictly dissipative CARE instances ($-\operatorname{sym}(A) \succeq \gamma I$ with $\gamma > 0$) solved by adaptive sketched tangential rational Krylov projection up to dimension $m$, determine the sharp minimum oblivious sketch dimension $\ell^{*}(m, \kappa, \varepsilon)$ -- together with the minimal structural embedding requirements on $\operatorname{range}([U, AU])$ or adaptive-history decoupling -- guaranteeing with high probability that the sketched reduced CARE retains a unique symmetric stabilizing solution at every adaptive step without full-space orthogonalization.
2. **Sharp Selective Orthogonalization Depth $d$ for Basis Conditioning**: For `SGS1` selective orthogonalization with sketch distortion $\varepsilon \in (0, 1/2)$ and basis dimension $m$, determine the sharp minimum selection depth $d^{*}(m, \kappa(A), \varepsilon)$ needed to bound the stored oblique basis condition number $\kappa_{2}(V)$ polynomially in $(m, \kappa(A))$ across $k$ tangential expansions while keeping long-vector orthogonalization cost subquadratic ($o(n m^{2})$), or prove that no fixed sublinear depth $d = o(m)$ can prevent exponential growth of $\kappa_{2}(V)$ for general nonnormal operators $A$.

## Known

**Background Reference**: Fei Xue (Clemson University) and Tianqi Zhang (Zhejiang University of Finance and Economics), *Sketched tangential rational Krylov methods for large Sylvester and Riccati equations*, arXiv:2612.00955v1 [math.NA], December 1, 2026 (`https://arxiv.org/html/2612.00955v1`).

**Technical Context and Formal Statement**:
Consider large-scale sparse matrix equations: the Sylvester equation $AX + X B^{T} + F G^{T} = 0$ ($A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{p \times p}$, $F \in \mathbb{R}^{n \times r}$, $G \in \mathbb{R}^{p \times r}$, $r \ll n, p$) and the continuous-time algebraic Riccati equation (CARE)
$$AX + X A^{T} - X C C^{T} X + F F^{T} = 0, \qquad C \in \mathbb{R}^{n \times c},$$
where one seeks the unique symmetric stabilizing solution $X = X^{T} \succeq 0$ such that the closed-loop spectrum satisfies $\sigma(A^{T} - C C^{T} X) \subset \mathbb{C}_{-}$.

In `arXiv:2612.00955v1`, Xue and Zhang develop **sketched tangential rational Krylov methods** with **selective orthogonalization (`SGS1`)**. Using an oblivious subspace embedding $S \in \mathbb{R}^{\ell \times n}$ ($\ell \ll n$, e.g., $\ell = 5 m_{\max}$), they maintain an unnormalized oblique basis $V \in \mathbb{R}^{n \times m}$ whose sketch has thin QR factorization $SV = Q_{V} K_{V}$, implicitly representing the sketch-orthonormal basis $U = V K_{V}^{-1}$ with sketch-induced left inverse $U_{\mathrm{L}}^{\dagger} = (SU)^{\dagger} S = Q_{V}^{T} S$. At each expansion step on a new block $Z$, `SGS1` forms $D = K_{V}^{-1} Q_{V}^{T} S Z$, selects only the $d$ rows $\mathcal{J}$ of largest norm, and subtracts $V(:, \mathcal{J}) D(\mathcal{J}, :)$, reducing long-vector orthogonalization cost from $O(n m q)$ to $O(n d q)$.

The paper's analysis exposes two sharp structural gaps:
1. **Adaptive Sketching and CARE Destabilization**: For Sylvester equations (Theorems 2-3), the error bound $\|X - X_{s}\|_{\mathcal{L}}^{2} \le (\theta_{k}\|X\|_{\mathcal{L}} + \|\mathcal{G}_{k}\|_{\mathcal{L}})^{2} + \frac{\Lambda_{o}}{\widehat{s}^{2}}\|\delta H Y_{o} + Y_{o}\delta J^{T}\|_{F}^{2}$ controls $\|\delta H\|_{2} \le \frac{\varepsilon}{1 - \varepsilon}\|E_{o}\|_{2}$ only **conditionally** on the realized adaptive trial space (Supplement Section 1.2), because shifts and tangential directions depend on the sketch history. Worse, for CARE, Supplement Section 2.1 constructs an explicit counterexample ($A = -\operatorname{diag}(1, 2)$, $U = F = (1, 1)^{T}/\sqrt{2}$, $C = (1, -1)^{T}/\sqrt{2}$, $S = \sqrt{2}(3, -2)$) where $S$ is an **exact isometry on $\operatorname{range}(U)$** ($SU = 1$), yet the sketched reduced CARE has $H = (SU)^{T} S A U = +1 > 0$ and $C_{r} = 0$, so **no stabilizing reduced CARE solution exists** even though $A$ is strictly dissipative! Theorem 4 therefore requires an external dissipative Lyapunov witness $P \succ 0$ and $4 m_{0}^{2} n_{0} \delta < 1$.
2. **Stored-Basis Conditioning vs. Selective Depth $d$**: In Section 5.6, high-accuracy Sylvester runs show that `SGS1` with $d = m_{\max}/4$ suffers stored-basis condition-number blowup up to $\kappa_{2}(V) = 1.07 \times 10^{12}$ (compared with $8.23 \times 10^{7}$ at $d = m_{\max}/2$), creating rounding sensitivity in triangular solves with $K_{V}$ even when $U = V K_{V}^{-1}$ is well-conditioned in exact arithmetic.

## Sources

- [Sketched tangential rational Krylov methods for large Sylvester and Riccati equations (arXiv:2612.00955)](https://arxiv.org/abs/2612.00955)
