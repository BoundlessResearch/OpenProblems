# Is the graded q-Ehrhart series of every lattice polytope a rational function (Reiner–Rhoades)?

## Question

For a lattice polytope $P\subset\mathbb R^n$ (convex hull of finitely many integer points) and $m\ge0$ let $Z_m=\mathbb Z^n\cap mP$ and let $R(Z_m)=S/\operatorname{gr}I(Z_m)$ be the graded orbit-harmonics ring, where $S=\mathbb R[x_1,\dots,x_n]$, $I(Z_m)$ is the vanishing ideal and $\operatorname{gr}$ takes top-degree components; equivalently $\dim R(Z_m)_j$ is the number of new dimensions that polynomials of degree exactly $j$ add to the space of functions on $Z_m$ spanned by polynomials of degree $\le j-1$. Put $i_P(m;q)=\operatorname{Hilb}(R(Z_m),q)$, $E_P(t,q)=\sum_{m\ge0}i_P(m;q)t^m$, and let $\overline{E}_P(t,q)=\sum_{m\ge1}\operatorname{Hilb}(R(\mathbb Z^n\cap\operatorname{relint}(mP)),q)t^m$. Is it true that for every lattice polytope $P$ there are pairs $(a_i,b_i)\neq(0,0)$, $i=1,\dots,\nu$, and polynomials $N,\overline N\in\mathbb Z[t,q]$ with $E_P=N/D$ and $\overline E_P=\overline N/D$ over the common denominator $D=\prod_i(1-q^{a_i}t^{b_i})$?

## Known

Reiner and Rhoades (arXiv:2407.06511, Conjecture 1.1) conjecture this rationality (necessarily with $\nu\ge\dim P+1$) together with nonnegative numerators for simplices when $\nu=\dim P+1$ and the q-reciprocity $q^d\overline E_P(t,q)=(-1)^{d+1}E_P(t^{-1},q^{-1})$; the abstract says "We conjecture that this q-Ehrhart series is a rational function". At $q=1$ the series specialise to the classical Ehrhart series. They verify it for several families including segments (where $E_P=(1+t\,q[v-1]_q)/((1-t)(1-tq^v))$), cubes, standard simplices, cross-polytopes and order and chain polytopes. Later work proves rationality for unimodular zonotopes (arXiv:2603.07873), for hyperplane slices of cubes including hypersimplices (arXiv:2608.27438) and via finitely generated harmonic algebras for type $A$ alcoved polytopes (arXiv:2611.35674). Cavey (arXiv:2508.19176) disproves the companion conjecture that the harmonic algebra is always finitely generated, so that route to rationality fails in general. No general proof or counterexample was found in arXiv and web searches in December 2026. This record states only the rationality part with integer numerators over one common product denominator, not the positivity or reciprocity parts. A scratch computation of the rank-difference Hilbert function agrees with the segment formula and with the unit square.

## Sources

- [Harmonics and graded Ehrhart theory (Reiner, Rhoades)](https://arxiv.org/abs/2407.06511)
- [Graded Ehrhart theory and toric geometry (Cavey)](https://arxiv.org/abs/2508.19176)
- [Graded Ehrhart Theory of Unimodular Zonotopes](https://arxiv.org/abs/2603.07873)
- [Graded Ehrhart theory for hypersimplices](https://arxiv.org/abs/2608.27438)
