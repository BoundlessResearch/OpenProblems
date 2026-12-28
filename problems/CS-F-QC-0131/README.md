# Explicit Expression for the Optimal Error Exponent of Quantum Antidistinguishability

## Question

Let $\rho_1, \dots, \rho_r$ ($r \ge 3$) be finite-dimensional quantum states with strictly positive prior probabilities $p_1, \dots, p_r$ ($\sum_{i=1}^r p_i = 1$) on a finite-dimensional Hilbert space $\mathcal{H}$. In $n$-copy quantum antidistinguishability (equivalently, quantum $(r - 1)$-state or hypothesis exclusion), a POVM $\Lambda^{(n)} = \{\Lambda_1^{(n)}, \dots, \Lambda_r^{(n)}\}$ on $\mathcal{H}^{\otimes n}$ outputs an index $i$ guessing that the true state is not $\rho_i$, incurring error probability $\sum_{i=1}^r p_i \operatorname{Tr}[\Lambda_i^{(n)} \rho_i^{\otimes n}]$. Let $p_{\mathrm{err}}(\rho_{[r]}^{\otimes n}, p)$ be the infimum error probability over all $n$-copy POVMs.

What is an explicit expression for the optimal asymptotic error exponent
$$E_{\mathrm{excl}}(\rho_{[r]}) = \lim_{n \to \infty} -\frac{1}{n} \ln p_{\mathrm{err}}(\rho_{[r]}^{\otimes n}, p)$$
for general ensembles of mixed (in particular, full-rank) quantum states?

## Known

- Mishra, Nussbaum, and Wilde (`arXiv:2309.03723v2`, *Letters in Mathematical Physics* 114:76, 2024) determined the exact optimal error exponent in the classical setting—showing it equals the multivariate classical Chernoff divergence—and derived upper and lower bounds in the quantum setting via best pairwise Chernoff divergences, a single-letter semidefinite programming upper bound, and minimal and maximal multivariate quantum Chernoff divergences, leaving the quantum case open (*Abstract*: *"It remains an open problem to obtain an explicit expression for the optimal error exponent for quantum antidistinguishability."*).
- Ji, Mishra, Mosonyi, and Wilde (`arXiv:2407.13728v4`, updated March 2026) established an improved converse bound given by the multivariate log-Euclidean Chernoff divergence and proved that the exponent becomes infinite whenever the ensemble contains at least three distinct pure states (in sharp contrast with two pure states). In Section 6.2 (`Future directions`), they note that the log-Euclidean upper bound is not achievable in general (failing already for $r = 2$), showing that the true exponent must lie outside the family of barycentric Chernoff divergences, and reiterate: *"The foremost open problem is to provide an exact expression for the error exponent of state exclusion."*
- Ji, Mishra, Mosonyi, and Wilde (`arXiv:2501.09712v2`, updated October 2025) developed further divergence-radius converse bounds, while no explicit formula for mixed full-rank ensembles with $r \ge 3$ is known.

## Sources

- Hemant K. Mishra, Michael Nussbaum, and Mark M. Wilde (2024), *On the optimal error exponents for classical and quantum antidistinguishability* ([arXiv:2309.03723v2](https://arxiv.org/abs/2309.03723)), Abstract, Section 1.1 (Contributions), and Section 7 (Conclusion).
- Kaiyuan Ji, Hemant K. Mishra, Milán Mosonyi, and Mark M. Wilde (2024/2026), *Barycentric bounds on the error exponents of quantum hypothesis exclusion* ([arXiv:2407.13728v4](https://arxiv.org/abs/2407.13728)), Section 6.2.
- Kaiyuan Ji, Hemant K. Mishra, Milán Mosonyi, and Mark M. Wilde (2025), *Converse bounds for quantum hypothesis exclusion: A divergence-radius approach* ([arXiv:2501.09712v2](https://arxiv.org/abs/2501.09712)).
