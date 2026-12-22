# Is the EPR* local Hamiltonian problem in BPP?

## Question

For a two-qubit system write $|\psi^+\rangle=(|01\rangle+|10\rangle)/\sqrt{2}$ and $|\phi^-\rangle=(|00\rangle-|11\rangle)/\sqrt{2}$, and for a **single fixed** rational parameter $b \in [-1, 1]$ (with polynomial bit-length) define the $4\times 4$ Hermitian interaction term $K_{\mathrm{EPR}}^b = (b+1)\,|\psi^+\rangle\langle\psi^+| + (b-1)\,|\phi^-\rangle\langle\phi^-|$ (`arXiv:2604.13026v1`, Definition 1, p. 4, eq. (2)). For each fixed $b \in [-1, 1]$, an instance of $\mathrm{EPR}^*$ (i.e., $S = \{K_{\mathrm{EPR}}^b\}$) consists of a simple undirected graph on vertices $[n]$ (qubits) with edge set $E$, positive rational weights $0 < w_{ij} \le \operatorname{poly}(n)$ of polynomial bit-length giving $H = \sum_{(i,j)\in E} w_{ij}\,(K_{\mathrm{EPR}}^b)_{ij}$, and rational thresholds $a < c$ with $c - a \ge 1/\operatorname{poly}(n)$. The promise problem asks to decide whether $\lambda_{\min}(H) \le a$ or $\lambda_{\min}(H) \ge c$. Question: is $\mathrm{EPR}^*$ in $\mathrm{BPP}$ (for every fixed $b \in [-1, 1]$), i.e., is there a bounded-error randomized polynomial-time algorithm deciding this $1/\operatorname{poly}(n)$-gap promise problem?

## Known

Kunal Marwaha and Sud ("A complexity phase transition at the EPR Hamiltonian", arXiv:2604.13026v1, 14 April 2026; accepted to ITCS 2027 / QIP 2027) show that positive-weight symmetric 2-local Hamiltonian problems fall into one of three complexity phases ($\mathrm{QMA}$-complete, $\mathrm{StoqMA}$-complete, or reducible to $\mathrm{EPR}^*$). They state verbatim: *"Inspired by empirically efficient algorithms for EPR, we conjecture that EPR* is in BPP"*, noting that if true it would complete the classification and make $\mathrm{EPR}^*$ the transition point between easy and hard local Hamiltonians.

$\mathrm{EPR}^*$ generalizes King's EPR problem (arXiv:2209.02589): $b = -1$ gives EPR (up to a change of basis), $b = 1$ is in $\mathrm{P}$, and $b = 0$ is the ferromagnetic XY model, in $\mathrm{BPP}$ by Bravyi and Gosset (arXiv:1612.05602). Known positive results for EPR include constant-factor ground-energy approximation algorithms (King; Ju and Nagda, arXiv:2504.10712, ratio $\approx 0.809$; Apte et al., arXiv:2504.15276; arXiv:2512.09896), rather than a $\mathrm{BPP}$ decision procedure achieving inverse-polynomial additive accuracy ($1/\operatorname{poly}(n)$ promise gap). In July 2026, Rayudu and Takahashi ("Spectral gap of Lee-Yang Hamiltonians", arXiv:2607.10765, 12 July 2026) placed the $b = -1$ EPR ground-state energy problem in $\mathrm{BQP}$ (improving on $\mathrm{StoqMA}$; see also Liu and Wu, arXiv:2604.27886), while $\mathrm{EPR}$ / $\mathrm{EPR}^* \in \mathrm{BPP}$ remains open as of December 2026. Distinct from CS-F-QC-0055 and CS-F-QC-0058.

## Sources

- [A complexity phase transition at the EPR Hamiltonian (arXiv:2604.13026)](https://arxiv.org/abs/2604.13026)
- [Improved approximation algorithms for the EPR Hamiltonian (arXiv:2504.10712)](https://arxiv.org/abs/2504.10712)
- [Rayudu & Takahashi, Spectral gap of Lee-Yang Hamiltonians (arXiv:2607.10765)](https://arxiv.org/abs/2607.10765)
- [King, arXiv:2209.02589](https://arxiv.org/abs/2209.02589)
- [Bravyi & Gosset, arXiv:1612.05602](https://arxiv.org/abs/1612.05602)
- [Apte et al., arXiv:2504.15276](https://arxiv.org/abs/2504.15276)
- [arXiv:2512.09896](https://arxiv.org/abs/2512.09896)
