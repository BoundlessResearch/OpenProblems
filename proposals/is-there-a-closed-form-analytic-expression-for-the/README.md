# Does Schmidt attainment hold for the second stabiliser Rényi entropy ($M_2$) non-local magic of bipartite pure qudits of prime local dimension $d$?

## Question

Let $|\psi\rangle \in \mathbb{C}^d \otimes \mathbb{C}^d$ be a normalized bipartite pure qudit state of **prime** local dimension $d$ with Schmidt coefficients $\lambda = (\lambda_0, \dots, \lambda_{d-1})$, and measure magic specifically by the **second stabiliser Rényi entropy**
$$M_2(|\psi\rangle) = -\ln\!\left(d^{-2} \sum_{a,b,c,d'} \left|\operatorname{Tr}\!\left(\rho\, P_{abcd'}\right)\right|^4\right),$$
where $\rho = |\psi\rangle\langle\psi|$ and $P_{abcd'} = (X^a Z^b) \otimes (X^c Z^{d'})$ are generalized two-qudit Pauli operators (Busoni et al., arXiv:2603.09155v2, Sec. III, Eqs. 33–35). Define the computational-basis Schmidt alignments $\mathcal{S}_\lambda = \{|\psi_{\lambda,\pi}\rangle = \sum_{j=0}^{d-1} \lambda_{\pi(j)} |jj\rangle : \pi \in S_d\}$.

Because local unitaries $U_A \otimes U_B \in \mathrm{SU}(d) \otimes \mathrm{SU}(d)$ preserve the Schmidt spectrum, the non-local magic $\mathscr{M}_d(|\psi\rangle) = \min_{U_A, U_B \in \mathrm{SU}(d)} M_2[(U_A \otimes U_B)|\psi\rangle]$ is automatically some function of $\lambda$; the substantive open conjecture is **Hypothesis 1 (Schmidt attainment, Eq. 35)**: does
$$\min_{U_A, U_B \in \mathrm{SU}(d)} M_2\!\left[(U_A \otimes U_B)|\psi\rangle\right] = \min_{|\phi\rangle \in \mathcal{S}_\lambda} M_2(|\phi\rangle)$$
hold for every normalized bipartite pure state $|\psi\rangle \in \mathbb{C}^d \otimes \mathbb{C}^d$ of prime local dimension $d$, yielding the closed-form formula $\mathscr{M}_d = -\ln\!\left(\max_{\lambda'} F_d(\lambda')\right)$ (Eq. 43, maximizing over permutations $\lambda'$ modulo cyclic shifts, with $F_d$ as in Eq. 42)?

## Known

Giorgio Busoni, John Gargalionis, Ewan N. V. Wallace, and Martin J. White ("Analytic formulae for nonlocal nonstabiliserness in bipartite systems of qutrits and ququints", arXiv:2603.09155, v1 10 March 2026, v2 16 October 2026; *Phys. Rev. A* 114, 042414, 2026, doi:10.1103/jh55-rmc6, US-spelling title) state **Hypothesis 1** verbatim in Section III (Eqs. 34–35): *"Schmidt attainment holds in dimension $N$ if, for every such state, $\min_{U_A, U_B \in \mathrm{SU}(N)} M[(U_A \otimes U_B)|\psi\rangle] = \min_{|\phi\rangle \in \mathcal{S}_\lambda} M(|\phi\rangle)$, where $M$ is the second stabiliser Rényi entropy."* Immediately following Eq. (35), they write verbatim: *"Equivalently, Schmidt attainment holds if and only if the fourth-moment sum $\sum_{abcd} |t_{abcd}|^4$ attains its maximum over the local-unitary orbit of $|\psi\rangle$ at a state in $\mathcal{S}_\lambda$."*

Only the qubit case $d = 2$ is proved exact; the explicit analytic formulae derived for $d = 3$ (qutrits) and $d = 5$ (ququints) are **conditional on Hypothesis 1** and supported by numerical optimization (Appendix A), not unconditionally proved. For composite local dimensions, Schmidt attainment can fail.

Related 2026 developments use different magic measures or target distinct questions without resolving $M_2$ Schmidt attainment for prime $d \ge 3$:
- Sierant ("Exact quantification of nonlocal magic", arXiv:2608.28563v2) proves an exact closed form for nonlocal **stabiliser fidelity** $F_{\mathrm{NL}}^{(p)}$ for arbitrary prime local dimension $p$ (Supplementary Section S7, Theorem S3, *Prime-qudit formula*), while leaving the second stabiliser Rényi entropy ($M_2$) optimization open.
- Viscardi, Leone, and Hamma (arXiv:2609.04119v2) treat $n$-qubit states under log-stabiliser fidelity; Franchini & Giampaolo (arXiv:2608.02745v2), Torre–Franchini–Giampaolo (arXiv:2607.07808v2), and Liu & Cui (arXiv:2607.10714v2, citing arXiv:2603.09155) study adjacent non-local magic questions.

Cross-referenced with site entries `CS-F-QC-0066` (arXiv:2609.13106v2, multiqubit SRE CB-optimality) and `CS-F-QC-0114` (arXiv:2607.07197v1, maximal two-qudit $M_2$, citing Busoni et al. for the two-qutrit lower frontier). Hypothesis 1 for $M_2$ at prime $d \ge 3$ remains open as of December 2026.

## Sources

- [Analytic formulae for nonlocal nonstabiliserness in bipartite systems of qutrits and ququints (arXiv:2603.09155)](https://arxiv.org/abs/2603.09155)
- [Physical Review A 114, 042414 (2026, doi:10.1103/jh55-rmc6)](https://doi.org/10.1103/jh55-rmc6)
- [Sierant, Exact quantification of nonlocal magic (arXiv:2608.28563)](https://arxiv.org/abs/2608.28563)
- [Viscardi, Leone & Hamma, Non-local Magic: closed-form solution and equivalence with magic of purification (arXiv:2609.04119)](https://arxiv.org/abs/2609.04119)
- [Liu & Cui (arXiv:2607.10714)](https://arxiv.org/abs/2607.10714)
