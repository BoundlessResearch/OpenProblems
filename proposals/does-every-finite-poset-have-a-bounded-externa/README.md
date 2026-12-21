# Does every finite poset have a bounded external saturation number $\mathrm{exsat}(n,P)$?

## Question

Work in the Boolean lattice $\mathcal{B}_m=(2^{[m]},\subseteq)$ on $[m]=\{1,\dots,m\}$. A family $\mathcal{G}$ is a strong copy of a poset $P$ if some poset-isomorphism maps $P$ onto $\mathcal{G}$; $\mathcal{F}$ is strong $P$-free if it contains no strong copy. For $A\subseteq\{n+1,\dots,N\}$ write $A\mathcal{B}_n=\{A\cup B: B\subseteq[n]\}$ and $\pi(S)=S\cap[n]$. A family $\mathcal{F}\subseteq\mathcal{B}_N$ is external $P$-saturated for $\mathcal{B}_n$ (witness $A$) if (i) $\mathcal{F}$ is strong $P$-free, (ii) for every $G\in A\mathcal{B}_n\setminus\mathcal{F}$ the family $\mathcal{F}\cup\{G\}$ contains a strong copy of $P$, and (iii) $\pi$ is injective on $\mathcal{F}$. Let $\mathrm{exsat}(n,P)$ be the least size of such a family (over all $N$ and $A$). Is it true that for every finite poset $P$ there is a constant $C_P$, independent of $n$, with $\mathrm{exsat}(n,P)\le C_P$ for all $n$?

## Known

Pálvölgyi and Patkós (Projective and external saturation problem for posets, arXiv:2306.10387; Order 42, 2025) introduce external saturation as a symmetric relaxation of poset saturation, state this as their Conjecture 1.9, and prove it in special cases; they report that they have no example of a poset with unbounded external saturation number. The dichotomy results for the ordinary saturation number $\mathrm{sat}^*(n,P)$ and the projective saturation number remain valid for external saturation. For ordinary induced poset saturation, Freschi, Piga, Sharifzadeh and Treglown established a polynomial upper bound, and Ivan and Jaffe (Gluing posets, 2025) study a related dichotomy, but neither resolves the boundedness question for external saturation. No resolution was found as of December 2026.

## Sources

- [Projective and external saturation problem for posets](https://arxiv.org/abs/2306.10387)
- [Order (Springer), vol. 42 (2025): journal version](https://doi.org/10.1007/s11083-024-09674-w)
