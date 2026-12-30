# Intermediate Minimax Sample Complexity for Quantum Entropy Estimation under Fixed Rank-One Measurements

## Question

Given $n$ independent, identically distributed outcomes from a single fixed rank-one positive operator-valued measure (POVM) $M(dz) = d\,P_z\,\nu(dz)$ on $\mathbb{C}^d$ satisfying $\int P_z\,\nu(dz) = I/d$ (in particular, a finite equal-weight exact complex projective $2$-design or the Haar covariant measurement, where the normalized trace-zero frame spread is $\kappa_\nu = 1$), what is the minimax mean-squared error $R_{n,d}^*(\nu) = \inf_{\widehat S} \sup_{\rho \in \Theta_d} \mathbb{E}_\rho[(\widehat S - S(\rho))^2]$ for estimating the von Neumann entropy $S(\rho) = -\operatorname{tr}(\rho \log \rho)$ in the intermediate sample-size regime $d^2 \lesssim n \lesssim d^3 \log^3 d$? In particular, what is the optimal sample complexity $n$ (between $\Omega(d^2)$ and $O(d^3 \log^3 d)$) needed to achieve bounded uniform mean-squared error?

## Known

- In *A Frame-Spread Lower Bound for Quantum Entropy Estimation under Fixed Rank-One Measurements* (`arXiv:2610.00270v1`, August 2026), Xinyu Song proves that for any fixed rank-one POVM with normalized trace-zero frame spread $\kappa_\nu = (d+1)\|\mathcal{F}_{\nu,0}\|_{2\to 2} \in [1, d+1]$ and any $1 \le n \le c_2 d^2 / \kappa_\nu$, the global minimax mean-squared error satisfies $R_{n,d}^*(\nu) \ge c_1 \log^2\{d^2/(\kappa_\nu n)\}$. For bounded frame spread ($\kappa_\nu = O(1)$), the minimax risk stays $\Theta(\log^2 d)$ throughout $n \lesssim d^{2-a}$ for every fixed $a \in (0, 2)$, establishing an $\Omega(d^2)$ sample lower bound for fixed uniform accuracy (matching mixedness testing reductions from Liu and Acharya, COLT 2024).
- On the upper-bound side, combining the projected least-squares tomography concentration bounds of Guţă, Kahn, Kueng, and Tropp (*J. Phys. A* 53(20):204001, 2020) with Audenaert's sharp entropy continuity estimate gives uniformly bounded entropy risk once $n \ge C d^3 \log^3 d$ for finite equal-weight exact $2$-designs and the Haar covariant measurement (`arXiv:2610.00270v1`, Proposition 3.4).
- A companion paper by Song (`arXiv:2609.29485v1`, August 2026) proves a global van Trees lower bound $(d/n)\log^2\{n/(4d)\}$ for $n \ge Cd$ and characterizes local risk on operator-norm balls around $I/d$, while recent subquadratic $o(d^2)$ algorithms by Chen, Gao, and Wang (`arXiv:2608.11151`, October 2026) and Huang et al. (`arXiv:2609.40179`, September 2026) rely on collective multi-copy measurements or coherent purified query access rather than fixed independent single-copy measurements. Thus the global minimax rate for $d^2 \lesssim n \lesssim d^3 \log^3 d$ under fixed independent rank-one measurements remains open.

In the primary source ([arXiv:2610.00270](https://arxiv.org/abs/2610.00270)), the authors state verbatim: "Existing tomography bounds give bounded risk from $O(d^3\log^3 d)$ observations for finite equal-weight exact designs and the Haar covariant measurement, while the intermediate minimax regime remains open."

## Sources

- Xinyu Song (2026), *A Frame-Spread Lower Bound for Quantum Entropy Estimation under Fixed Rank-One Measurements* ([arXiv:2610.00270v1](https://arxiv.org/abs/2610.00270)), Abstract, Section 1, and Section 3.
- Xinyu Song (2026), *Local and Global Risk Bounds for Quantum Entropy Estimation under Projective-Design Measurements* ([arXiv:2609.29485v1](https://arxiv.org/abs/2609.29485)).
- Madalin Guţă, Jonas Kahn, Richard Kueng, and Joel A. Tropp (2020), *Fast state tomography with optimal error bounds*, *J. Phys. A: Math. Theor.* 53(20):204001.
