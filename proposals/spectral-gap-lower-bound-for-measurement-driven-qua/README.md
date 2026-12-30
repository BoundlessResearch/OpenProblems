# Spectral Gap Lower Bound for Measurement-Driven Quantum SAT Solvers

## Question

In the measurement-driven quantum $k$-SAT solver of Schreiber, Kramer, Nietner, and Eisert (2025), an instance $\phi(n, m)$ is encoded into a frustration-free Hamiltonian $H(\theta)$ on $(\mathbb{C}^2)^{\otimes n}$ parameterized by a tunable rotation angle $\theta$. Establish a non-trivial lower bound on the worst-case spectral gap $\Delta = \Delta(H(\theta))$: specifically, find a constant $\beta = \beta(\theta, k)$ with $1 < \beta < 2$ such that
$$\Delta = \Omega(\beta^{-n}),$$
and characterize the exact dependence of $\beta(\theta, k)$ on the clause width $k$ and rotation angle $\theta$ (equivalently, bound the worst-case Friedrichs angle between the respective images of the generalized clause measurement layers as a function of $(\theta, n, m, k)$).

## Known

- Schreiber, Kramer, Nietner, and Eisert (2025) prove that the runtime of the measurement-driven quantum algorithm is governed by an exponential trade-off between the Hamiltonian spectral gap $\Delta$ and the driving measurement success probability, both controlled by $\theta$.
- Combined with their new readout routine, perfect-hash measurement parallelization, and amplitude amplification, establishing $\Delta = \Omega(\beta^{-n})$ with $\beta(\theta, k) < 2$ directly yields improved worst-case quantum runtimes for $k$-SAT and could potentially demonstrate a super-quadratic quantum advantage over brute-force search.
- Determining the smallest valid base $\beta(\theta, k)$ (tightest asymptotic spectral-gap scaling) remains open.

In the primary source ([arXiv:2511.09647](https://arxiv.org/abs/2511.09647)), the authors state verbatim: "A problem we leave open is to establish a non-trivial lower bound on the spectral gap as a function of the rotation angle."

## Sources

- Franz J. Schreiber, Maximilian J. Kramer, Alexander Nietner, and Jens Eisert (2025), *A measurement-driven quantum algorithm for SAT: Performance guarantees via spectral gaps and measurement parallelization* ([arXiv:2511.09647v1](https://arxiv.org/abs/2511.09647)), Abstract and Section 5.1 (`Open problem`).
