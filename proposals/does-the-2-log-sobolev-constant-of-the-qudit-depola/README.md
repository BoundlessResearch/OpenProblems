# Does the 2-log-Sobolev constant of the qudit depolarizing semigroup tensorize exactly?

## Question

Let $\sigma$ be a full-rank density matrix on $\mathbb C^d$, $d\ge2$, and $L_\sigma(A)=A-\mathrm{Tr}(\sigma A)\mathbf 1$. Let $L_\sigma^{(n)}=\sum_{i=1}^n\mathrm{id}^{\otimes(i-1)}\otimes L_\sigma\otimes\mathrm{id}^{\otimes(n-i)}$ with invariant state $\sigma^{\otimes n}$, and let $\alpha_2$ denote the 2-log-Sobolev constant (with respect to the KMS-weighted $2$-entropy and Dirichlet form). Is $\alpha_2(L_\sigma^{(n)})=\alpha_2(L_\sigma)$ for all $n$?

## Known

Dong, Gao, Ou, Yao and Zhou (arXiv:2606.17729, Section 1.4, open problem (1)) ask whether exact tensorization holds as in the qubit case; they prove dimension-free approximate tensorization with constant $2/(3\ln2)\approx0.96$. For qubits exact tensorization is due to King and to Beigi, Datta and Rouzé (arXiv:1804.10100), who also compute the single-site constant $\alpha_2(L_\sigma)=(1-2\lambda_{\min})/\ln(1/\lambda_{\min}-1)$; Temme, Pastawski and Kastoryano gave earlier quasi-tensorization results. The inequality $\alpha_2(L_\sigma^{(n)})\le\alpha_2(L_\sigma)$ always holds. Related entries: CS-F-QC-0092, CS-F-QC-0007. arXiv searches in December 2026 found no resolution.

In the primary source ([arXiv:2606.17729](https://arxiv.org/abs/2606.17729)), the authors state verbatim: "We prove approximate tensorization for hypercontractivity and logarithmic-Sobolev constants for a class of primitive reversible quantum Markov semigroups satisfying the positive off-diagonal scaling (PODS) condition."

## Sources

- [Dimension-Free Approximate Tensorization of Quantum Hypercontractivity for Qudit Depolarizing Semigroups](https://arxiv.org/abs/2606.17729)
- [Quantum reverse hypercontractivity: its tensorization and application to strong converses](https://arxiv.org/abs/1804.10100)
