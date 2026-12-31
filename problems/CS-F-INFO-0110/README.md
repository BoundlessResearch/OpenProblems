# Does the von Neumann entropy satisfy the Zhang–Yeung inequality for every four-party quantum state?

## Question

Let $\rho_{ABCD}$ be a density matrix (positive semidefinite, trace $1$) on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}\otimes\mathbb C^{d_C}\otimes\mathbb C^{d_D}$ with arbitrary finite local dimensions. For a set $R$ of parties let $\rho_R$ be the partial trace of $\rho$ over the other parties and $S(R)=-\operatorname{Tr}\rho_R\ln\rho_R$ its von Neumann entropy, and put $I(X:Y\mid Z)=S(XZ)+S(YZ)-S(Z)-S(XYZ)$ and $I(X:Y)=S(X)+S(Y)-S(XY)$. Does every such state satisfy the Zhang–Yeung inequality (in the Dougherty–Freiling–Zeger form) $$2I(A:B\mid C)+I(A:C\mid B)+I(B:C\mid A)+I(A:B\mid D)+I(C:D)-I(A:B)\ge0\,?$$

## Known

Fanizza (Quantum entropies violate classical entropy inequalities without entanglement, arXiv:2612.06097v1, Dec 2026) writes in Section 2: "Whether the ordinary four-party inequality (1.1) holds for every quantum state remains open." He exhibits a fully separable state violating the version of (1.1) in which every term is conditioned on a common quantum register $Q$, which disproves the Cadney–Linden–Winter conjecture that every balanced classical entropy inequality holds for von Neumann entropy; this does not decide the unconditioned four-party inequality. For classical (diagonal) states the inequality is the theorem of Zhang and Yeung (1998). Pippenger (The inequalities of quantum information theory, IEEE Trans. Inf. Theory 49 (2003)) showed that for three parties the quantum entropy cone is cut out by strong subadditivity and weak monotonicity, leaving open whether new inequalities appear for four or more parties. Linden and Winter (A new inequality for the von Neumann entropy, Commun. Math. Phys. 259 (2005), arXiv:quant-ph/0406162) proved a new inequality for von Neumann entropy valid under exact conditional-independence constraints, and Cadney, Linden and Winter (arXiv:1107.0624) gave infinitely many constrained inequalities; no unconstrained linear inequality beyond strong subadditivity and weak monotonicity is known. Balanced classical inequalities, Zhang–Yeung included, are known to hold for stabilizer states (Gross and Walter, J. Math. Phys. 54 (2013)), bosonic Gaussian states (via Chan 2003 and Rubboli et al., arXiv:2611.08254) and fermionic Gaussian states (Fanizza, Appendix A). Neither the OpenAI release nor the Valency list claims it, and arXiv and web searches (December 2026) found no resolution; the only 2026 arXiv paper with Zhang–Yeung in its title (arXiv:2609.35451) concerns the classical group-theoretic form. Related: the classical Ingleton score (CS-F-INFO-0050) and decidability of linear information inequalities (CS-E-DB-0001).

## Sources

- [Quantum entropies violate classical entropy inequalities without entanglement](https://arxiv.org/abs/2612.06097)
- [A new inequality for the von Neumann entropy](https://arxiv.org/abs/quant-ph/0406162)
- [Infinitely many constrained inequalities for the von Neumann entropy](https://arxiv.org/abs/1107.0624)
- [The inequalities of quantum information theory](https://doi.org/10.1109/TIT.2003.809569)
