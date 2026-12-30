# Exact Value of the Critical Parameter for Stavskaya's Process on the One-Dimensional Integer Lattice

## Question

Stavskaya's process is a synchronous discrete-time two-state probabilistic cellular automaton on $\mathbb{Z}$ (a one-dimensional discrete-time analogue of the contact process). Following Couronné (2025), each site $i \in \mathbb{Z}$ takes value $0$ (vacant) or $1$ (occupied); at each time step with noise parameter $\alpha \in [0, 1]$, site $i$ independently resets to $0$ with probability $\alpha$, and otherwise takes state $1$ if and only if both site $i$ and its adjacent neighbor $i+1$ (equivalently $i-1$) were in state $1$ at the previous step. The all-$0$ configuration is absorbing, and the process exhibits a sharp phase transition at a critical parameter $\alpha^* \in (0, 1)$: for $\alpha > \alpha^*$ the process is ergodic and converges to the all-$0$ measure, whereas for $\alpha < \alpha^*$ a non-trivial stationary measure exists and the process started from the all-$1$ configuration survives with positive probability.

Determine the exact value of the critical parameter $\alpha^*$. As stated by Couronné (2025): "Stavskaya's process, a discrete-time version of the contact process on $\mathbb{Z}$, is known to exhibit a phase transition at a critical parameter $\alpha^*$ whose exact value remains an open problem."

## Known

- **Existence and classical bounds:** Existence of a non-trivial critical parameter $\alpha^* \in (0, 1)$ was established by the Russian school of Markov processes (Toom et al., 1990), with classical rigorous bounds $0.09 < \alpha^* < 0.323$ (equivalently $\varepsilon^* = \alpha^*$ under the complement convention $0 \leftrightarrow 1$ used by Mendonça, 2011).
- **Dual-contour lower bounds:** Ramos et al. (2020) mapped survival of the process from the all-$1$ initial state to the non-percolation of dual-lattice contours and analyzed a short-memory recurrence over valid weighted walks, proving $\alpha^* > 0.11$ (reaching $0.125$ at level $n=1$ in Couronné's formulation).
- **Generalized recurrent bound:** Couronné (2025) extended the contour-walk framework by tracking path memories of length $3n - 1$ and forbidding all primitive balanced loops of order up to $n$, reducing contour convergence to the spectral radius condition $\rho(\mathbf{M}_n(p, q, \alpha)) < 1$. Evaluating $n = 7$ (memory length $20$, state space size $|\mathcal{S}_7| = 8{,}663{,}071$, optimal parameters $p = 1.415, q = 1.0$) establishes the sharpest rigorous lower bound $\alpha^* > 0.1370721$.
- **Numerical estimates:** Finite-size scaling Monte Carlo simulations by Mendonça (2011) place the critical threshold near $\alpha^* \approx 0.294511(4)$ and indicate that the transition belongs to the $(1+1)$-dimensional directed percolation universality class. Neither an exact analytic value nor a tight closed-form characterization of $\alpha^*$ is known.

In the primary source ([arXiv:2507.02452](https://arxiv.org/abs/2507.02452)), the authors state verbatim: "Stavskaya's process, a discrete-time version of the contact process on $\mathbb{Z}$, is known to exhibit a phase transition at a critical parameter $\alpha^*$ whose exact value remains an open problem."

## Sources

- Olivier Couronné, "An Improved Lower Bound for the Critical Parameter of the Stavskaya's Process via a Generalized Recurrent Method," `arXiv:2507.02452` (2025), https://arxiv.org/abs/2507.02452
- A. D. Ramos, C. S. Sousa, P. M. Rodríguez, and P. Cadavid, "An improved lower bound for the critical parameter of Stavskaya's process," *Bull. Aust. Math. Soc.* **102**(3):517–524 (2020), `arXiv:2001.11545`, https://arxiv.org/abs/2001.11545
- J. R. G. Mendonça, "A Monte Carlo investigation of the critical behavior of Stavskaya's probabilistic cellular automaton," *Phys. Rev. E* **83**:012102 (2011), `arXiv:1011.1489`, https://arxiv.org/abs/1011.1489
- A. L. Toom, N. B. Vasilyev, O. N. Stavskaya, L. G. Mityushin, G. L. Kurdyumov, and S. A. Pirogov, *Stochastic Cellular Systems: Ergodicity, Memory, Morphogenesis*, ed. R. Dobrushin, V. Kryukov, and A. Toom, Manchester University Press (1990)
