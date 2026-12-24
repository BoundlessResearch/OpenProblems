# Nikolski's conjecture: is the power bound in the Kreiss matrix theorem sublinear in the dimension for a fixed Kreiss constant?

## Question

For an $N\times N$ complex matrix $A$, the Kreiss constant is $\mathcal K(A)=\sup_{|z|>1}(|z|-1)\|(zI-A)^{-1}\|$ (spectral norm). Let $P(N,K)$ be the smallest number such that $\|A^n\|\le P(N,K)$ for all $n\ge1$ and all $N\times N$ matrices $A$ with $\mathcal K(A)\le K$. Is $P(N,K)=o(N)$ as $N\to\infty$ for every fixed $K\ge1$, i.e. $\lim_{N\to\infty}P(N,K)/N=0$?

## Known

Chalmoukis, Tsikalas and Yakubovich (Operators with small Kreiss constants, arXiv:2512.10025v2, Section 6): "Nikolski conjectured [22] that one should always be able to obtain sublinear growth in N in (1.2) as long as the Kreiss constant remains bounded." Here (1.2) is Spijker's bound $\|A^n\|\le eKN$ (sharp, by LeVeque and Trefethen, only along sequences with $K_N\to\infty$) and [22] is N. Nikolski, Sublinear dimension growth in the Kreiss Matrix Theorem, Algebra i Analiz 25(3) (2013). Nikolski proved $\sup_n\|A^n\|\le 2\pi K N^{1-\varepsilon}$ for diagonalisable matrices with unimodular eigenvalues, with $\varepsilon$ depending on the eigenvector basis constant; the general case is out of reach of his methods. Lower bounds: Spijker, Tracogna and Welfert showed $P(N,K)\ge C N^{1-\varepsilon}$ for suitable large $K=K(\varepsilon)$, refined by Nikolski for every $K>\pi+1$; Chalmoukis, Tsikalas and Yakubovich give lower bounds for $K$ close to $1$ (their Questions 6.1 and 6.2 ask about the exact power of $N$). Caveat: "sublinear" is read as $o(N)$; the stronger reading $P(N,K)\le C(K)N^{1-\varepsilon(K)}$ is a different statement. Related: Arnold (Polynomial gaps below linear growth for Kreiss bounded semigroups and operators, arXiv:2608.13397v4) proves $\|T^n\|\le C(n+1)^{1-\varepsilon_K}$ for Kreiss-bounded Hilbert-space operators, but $C$ depends on $T$ and the bound is in the time $n$, not the dimension $N$, so it does not settle the conjecture; arXiv:2608.29823 replaces $N$ by an effective dimension for $J$-selfadjoint matrices only. The resolvent-based Crouzeix conjecture (CS-F-SCI-0002) is a different matrix-norm question. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Operators with small Kreiss constants](https://arxiv.org/abs/2512.10025)
- [Sublinear dimension growth in the Kreiss Matrix Theorem (Nikolski, Algebra i Analiz 25(3), 2013)](https://www.mathnet.ru/eng/aa1336)
- [Polynomial gaps below linear growth for Kreiss bounded semigroups and operators](https://arxiv.org/abs/2608.13397)
