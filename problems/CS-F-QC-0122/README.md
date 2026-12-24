# Is there a universal Planckian bound on the quantum dynamical entropy rate, $s\le c/\beta$?

## Question

Consider a short-range quantum many-body Hamiltonian $H$ on a region of volume $V$ in the thermal state $\rho = e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$ at inverse temperature $\beta = 1/T$ (natural units $\hbar = k_B = 1$). Under **single-operator monitoring** of an observable $Q$ over steps $s \le t$ (with continuous-time limit $\delta t \to 0$ in Eq. 16), let $S_{\mathrm{CNT}} := S_{\mathrm{cl}}(p) - \sum_{s\le t}[S_{\mathrm{cl}}(p^s) - J_s]$ be Cao's simplified Connes–Narnhofer–Thirring quantum dynamical entropy, using natural logarithms (Eqs. 3, 8–10 of `arXiv:2507.20914v5`; distinct from the cumulative purification / mutual information $J$ (Eq. 7), whose asymptotic rate $\mathcal{J} := \lim_{t\to\infty,\delta t\to 0}\lim_{V\to\infty} J/t$ satisfies $\beta\mathcal{J} \le \pi/8$ for the mesoscopic Gaussian scheme (Eq. 19)). Define the dynamical entropy rate in the thermodynamic limit taken before the long-time limit: $s_{\mathrm{CNT}} = \lim_{t\to\infty}\lim_{V\to\infty} S_{\mathrm{CNT}}/t$.

Cao conjectures (Eq. 4) a universal Planckian bound for single-operator monitoring away from thermal critical points: there exists a dimensionless universal constant $c > 0$, independent of the short-range Hamiltonian $H$ and applying to a general class of monitored observables $Q$ and monitoring schemes, such that
$$s_{\mathrm{CNT}} = \lim_{t\to\infty}\lim_{V\to\infty} \frac{S_{\mathrm{CNT}}}{t} \le c\,T = \frac{c}{\beta}.$$
*(In the concrete case analyzed in the paper, $Q = V^{-1/2}\sum_x Q_x$ is a mesoscopic extensive observable with $\langle Q_x\rangle = 0$ monitored by the weak Gaussian scheme Eq. 14.)* Is this universal Planckian bound true, and what is the optimal constant $c$?

## Known

Xiangyu Cao ("Planckian bound on quantum dynamical entropy", `arXiv:2507.20914`, v1 July 2025, v5 July 2026; *Phys. Rev. Lett.* **137**, 030402 (2026)) introduces $S_{\mathrm{CNT}}$ and shows that a nonzero entropy rate can arise purely from thermal fluctuations of an extensive observable in a generic many-body system, outside classical or large-$N$ limits. For a mesoscopic extensive observable $Q = V^{-1/2}\sum_x Q_x$ monitored by the weak Gaussian scheme Eq. (14) (taking $\delta t \to 0$ in Eq. 16), he derives a long-time, thermodynamic-limit formula for $s_{\mathrm{CNT}}$ in terms of the retarded and Keldysh two-point correlation functions of $Q$ (via an emergent-Gaussianity argument from cluster decomposition). From this formula he obtains the analytic bound $\beta s_{\mathrm{CNT}} \le 0.57$ ($\approx 0.5742$, Eq. 18) without imposing the fluctuation–dissipation theorem (FDT), and a tighter numerical bound $\beta s_{\mathrm{CNT}} \le 0.375\dots$ (End Matter) once FDT is imposed; the rate generically vanishes for local (non-extensive) observables.

For the general conjecture (Eq. 4) beyond the Gaussian scheme, Cao surmises (stating he *"cannot prove"*) that the Gaussian monitoring scheme Eq. (14) is a renormalization-group fixed point of a large class of non-Gaussian monitoring schemes under temporal coarse-graining; thermal critical points are excluded. As of v5 (July 2026) and the PRL publication, the general bound remains open. arXiv and web searches in December 2026 found no proof or disproof.

## Sources

- [Planckian bound on quantum dynamical entropy (arXiv:2507.20914)](https://arxiv.org/abs/2507.20914)
- [Phys. Rev. Lett. 137, 030402 (2026)](https://doi.org/10.1103/wd91-v58h)
