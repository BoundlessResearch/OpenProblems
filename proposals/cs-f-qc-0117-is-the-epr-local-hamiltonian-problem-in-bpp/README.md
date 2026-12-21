# Is the EPR* local Hamiltonian problem in BPP?

## Question

For a two-qubit system write $|\psi^+\rangle=(|01\rangle+|10\rangle)/\sqrt{2}$ and $|\phi^-\rangle=(|00\rangle-|11\rangle)/\sqrt{2}$, and consider the one-parameter family of $4\times4$ Hermitian interaction terms $K^{b}=(b+1)\,|\psi^+\rangle\langle\psi^+|+(b-1)\,|\phi^-\rangle\langle\phi^-|$ for $b\in[-1,1]$. An EPR* instance is a graph on vertices $[n]$ (qubits) with edge set $E$, where each edge $(i,j)$ carries a parameter $b_{ij}\in[-1,1]$ and a weight $w_{ij}$ with $0<w_{ij}\le\operatorname{poly}(n)$, giving the Hamiltonian $H=\sum_{(i,j)\in E} w_{ij}\,(K^{b_{ij}})_{ij}$ (the term $K^{b_{ij}}$ acting on qubits $i,j$ and the identity elsewhere), together with thresholds $a<c$ with $c-a\ge 1/\operatorname{poly}(n)$. The task is the promise problem: decide whether the ground-state energy $\lambda_{\min}(H)\le a$ or $\lambda_{\min}(H)\ge c$. Question: is EPR* in $\mathrm{BPP}$, i.e. is there a bounded-error randomized polynomial-time algorithm that decides this promise problem (accepting yes-instances and rejecting no-instances each with probability at least $2/3$)?

## Known

Marwaha and Sud (A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026, 14 April 2026) show that the positive-weight symmetric 2-local Hamiltonian problems fall into one of three complexity phases (QMA-complete, StoqMA-complete, or reducible to EPR*), using perturbative gadgets whose recursion induces a renormalization-group-like flow on local terms but does not run in polynomial time. They state as a conjecture: "Inspired by empirically efficient algorithms for EPR, we conjecture that EPR* is in BPP", and note that if true it would complete the classification and make EPR* the transition point between easy and hard local Hamiltonians. EPR* generalizes the EPR problem of King: $b=-1$ gives EPR (up to a change of basis), $b=1$ is in P, and $b=0$ is the ferromagnetic XY model, in BPP by Bravyi and Gosset. Known positive results are ground-energy approximation algorithms for EPR (King; Ju and Nagda, arXiv:2504.10712, approximation ratio about 0.809; Apte et al.), not an exact randomized decision procedure; the December 2025 approximation paper arXiv:2512.09896 does not resolve the conjecture. arXiv and web searches in December 2026 found no proof; neither the OpenAI mathematics release nor the Valency list claims it. Distinct from CS-F-QC-0055 (is the commuting local Hamiltonian problem in NP?) and CS-F-QC-0058 (uniformly secure entanglement sharing).

## Sources

- [A complexity phase transition at the EPR Hamiltonian](https://arxiv.org/abs/2604.13026)
- [Improved approximation algorithms for the EPR Hamiltonian](https://arxiv.org/abs/2504.10712)
