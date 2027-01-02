# Average-Case Classical Hardness of Structured Underdetermined Degree-d Multivariate Polynomial Systems Over F_2 for Constant d > 2

## Question

Extending the Yamakawa-Zhandry (FOCS 2022) quantum algorithmic framework to algebraic equation solving, Briaud, Dinur, Ghosal, Jain, Lou, and Sahai (SODA 2026; arXiv:2509.07276v1, Sep 2025) construct a structured distribution of underdetermined degree-$d$ multivariate polynomial systems over $\mathbb{F}_2$ combining dense linear parity-check constraints $H y = 0$ (derived from a list-decodable linear code over $\mathbb{F}_{2^n}$) with blockwise polynomial constraints $p_i(y_i) = 0$ drawn from a 2-wise independent, shift-invariant distribution of degree at most $d$. While their expected polynomial-time quantum algorithm provably finds a solution for every constant $d \ge 2$ and the quadratic case $d = 2$ admits a polynomial-time classical attack, they conjecture that for every constant $d > 2$ (in particular cubic systems $d = 3$) no classical polynomial-time algorithm can find a solution with non-negligible probability. Resolve this conjecture: either construct a classical polynomial-time (or subexponential-time) algorithm that solves the structured degree-$d$ system for $d = 3$ (or general constant $d > 2$), or establish a formal reduction from a standard post-quantum or fine-grained cryptographic hardness assumption ruling out efficient classical solvers.

## Known

Determining whether structured cubic multivariate systems over $\mathbb{F}_2$ resist classical cryptanalysis while remaining quantumly tractable underpins non-relativized verifiable quantum advantage and post-quantum multivariate cryptography.

As stated in the primary source: "On the other hand, while solutions exist with high probability, we conjecture that for constant d > 2, it is classically hard to find one based on a thorough review of existing classical cryptanalysis."

## Sources

- [Quantum Advantage via Solving Multivariate Polynomials (arXiv:2509.07276)](https://arxiv.org/abs/2509.07276)
