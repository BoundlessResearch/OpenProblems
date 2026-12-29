# Generalised Wilkie conjecture (Binyamini–Hirata-Kohno–Kawashima–Salant): do intersections of a sharply o-minimal set with low-dimensional algebraic varieties of bounded degree and height grow polynomially?

## Question

Let $X\subseteq\mathbb R^n$ be definable in a sharply o-minimal ($\#$o-minimal) structure with sharp derivatives, and let $0\le k\le n-\dim X-1$. Write $\mathcal C^n_{k,g,h}$ for the set of $k$-dimensional subvarieties of $\mathbb C^n$ defined over $\overline{\mathbb Q}$ of degree at most $g$ and log-height at most $h$, and put $X(k,g,h)=\{x\in X: x\in W\text{ for some }W\in\mathcal C^n_{k,g,h}\}$. Let $X^{\mathrm{alg}(k)}$ be the set of $x\in X$ lying on some $(k+1)$-dimensional variety $W\subseteq\mathbb C^n$ with $\dim_x(X\cap W)\ge1$, and $X^{\mathrm{trans}(k)}=X\setminus X^{\mathrm{alg}(k)}$. Is there a polynomial $P_X$, depending only on $X$, such that $\#X^{\mathrm{trans}(k)}(k,g,h)\le P_X(g,h)$ for all $g,h\in\mathbb N$?

## Known

Binyamini, Hirata-Kohno, Kawashima and Salant (Counting theorems for algebraic relations, arXiv:2604.15189, 2026) state "we conjecture that after removing a suitable \"algebraic part\", this number grows polynomially in T -- a generalization of Wilkie's conjecture" (Conjecture 1). The case $k=0$ is the polylogarithmic counting theorem for $\#$o-minimal structures, which contains Wilkie's conjecture for $\mathbb R_{\exp}$ and was proved by Binyamini, Novikov and Zack (Sharply o-minimal structures and sharp cellular decomposition, arXiv:2209.10972). For fixed $g$ the bound $\#X^{\mathrm{trans}(k)}(k,g,h)\le\mathrm{poly}_{X,g}(h)$ holds (their Theorem 2). Their Proposition 2.3.3 shows that Conjecture 1 implies that the multiplicative rank of $G_\lambda(F)$ is bounded for one-parameter subgroups $G_\lambda$ of $(\mathbb R^*)^n$ and fields $F$ of transcendence degree $q<n-1$, hence that the transcendence degree of $\{e^{x_iy_j}\}$ tends to infinity for $\mathbb Q$-independent tuples, an open problem in transcendental number theory; the authors regard the full conjecture as out of reach. They also state a weaker form (Conjecture 3: the points lie in $\mathrm{poly}_X(g,h)$ balls of radius $e^{-(g+h)}$) and prove it for compact trajectories of polynomial vector fields with a variant of Nesterenko's D-property when $k<\sqrt n-1$ (Theorem 4). Searches of arXiv (sharply o-minimal with Wilkie; title queries) and of the web in December 2026 found no proof.

## Sources

- [Counting theorems for algebraic relations (Binyamini, Hirata-Kohno, Kawashima, Salant)](https://arxiv.org/abs/2604.15189)
- [Sharply o-minimal structures and sharp cellular decomposition (Binyamini, Novikov, Zack)](https://arxiv.org/abs/2209.10972)
