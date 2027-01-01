# Necessary and Sufficient Conditions for Well-Conditioned Solutions of the Sylvester Matrix Equation

## Question

Consider the real Sylvester matrix equation $AX - XB = C$, where $A \in \mathbb{R}^{m \times m}$, $B \in \mathbb{R}^{n \times n}$ have disjoint spectra, and $C \in \mathbb{R}^{m \times n}$ is given, so that a unique solution $X \in \mathbb{R}^{m \times n}$ exists. In backward-stability analysis of numerical Sylvester and Lyapunov solvers, Nick Higham posed the open problem of characterizing when the solution matrix $X$ itself is well-conditioned (i.e., has a bounded spectral condition number $\kappa_2(X) = \|X\|_2 \|X^+\|_2$). Fasi and Hashemi (arXiv:2609.04050v1) prove that $\kappa_2(X)$ can be arbitrarily large even when $A$, $B$, $C$, and the Kronecker sum $I_n \otimes A - B^T \otimes I_m$ are all perfectly conditioned, and establish general a priori bounds, diagonalizable-case bounds, matrix-exponential and Zolotarev lower bounds, and Lyapunov upper bounds for symmetric positive-definite or strictly dissipative $A$. Establish tight, computable necessary and sufficient spectral or structural conditions on $(A, B, C)$ that guarantee a bounded solution condition number $\kappa_2(X)$ for general non-normal Sylvester and Lyapunov equations, and characterize the exact sharpness gap between separation-based bounds and Zolotarev-number lower bounds.

## Known

Sylvester and Lyapunov equations are core computational primitives in control theory, model-order reduction, invariant-subspace computation, and scientific computing. Higham's question directly governs when small residuals imply small backward errors, and Fasi and Hashemi (arXiv:2609.04050v1) explicitly note that their bounds only partially answer this open problem.

As stated in the primary source: "We partially answer an open problem, posed by Nick Higham, concerning the conditioning of solutions to Sylvester and Lyapunov equations."

## Sources

- [Conditioning of solutions to the Sylvester equation (arXiv:2609.04050)](https://arxiv.org/abs/2609.04050)
