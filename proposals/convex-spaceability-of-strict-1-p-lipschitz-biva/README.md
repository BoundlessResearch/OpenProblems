# Convex Spaceability of Strict 1-p-Lipschitz Bivariate Copulas

## Question

Endow the space $\mathcal{C}_2$ of bivariate copulas on $[0, 1]^2$ with the supremum norm $d_\infty(C_1, C_2) = \sup_{(u,v) \in [0,1]^2} |C_1(u,v) - C_2(u,v)|$. For $p \in [1, \infty)$, a bivariate copula $C \in \mathcal{C}_2$ is called $1$-$p$-Lipschitz if
$$|C(u_1, v_1) - C(u_2, v_2)| \le \bigl(|u_1 - u_2|^p + |v_1 - v_2|^p\bigr)^{1/p}$$
for all $(u_1, v_1), (u_2, v_2) \in [0, 1]^2$. Let $\mathcal{C}_p \subset \mathcal{C}_2$ denote the family of $1$-$p$-Lipschitz bivariate copulas that are not $1$-$p'$-Lipschitz for any $p' > p$.

A subset $M \subseteq \mathcal{C}_2$ is *convex spaceable* if there exists a subset $K \subseteq M$ that is convex, closed in $(\mathcal{C}_2, d_\infty)$, and contains an infinite linearly independent family of copulas. For every $p \in [1, \infty)$, is the family $\mathcal{C}_p$ convex spaceable? (More generally, de Amo et al. also leave open the convex spaceability of the family $S_{1,s}$ of bivariate copulas with fractal support of prescribed Hausdorff dimension $s \in (1, 2)$.)

## Known

From the source abstract (arXiv:2602.06918):

> "In this paper, we investigate several subsets of $n$-copulas and $n$-quasi-copulas from the perspective of convex-lineability and the recently introduced concept of convex-spaceability."


- De Amo, Fernández-Sánchez, García-Fernández, and Úbeda-Flores (2026) introduce *convex spaceability* as a topological strengthening of convex lineability for nonlinear convex families such as copulas and quasi-copulas.
- They prove that several natural families of copulas and quasi-copulas are maximal spaceable convex lineable, including the set of asymmetric bivariate copulas (Theorem 3), bivariate copulas with maximal asymmetry measure (Theorem 4), proper $n$-quasi-copulas (Theorem 7), and proper $2$-quasi-copulas with a given nontrivial diagonal section (Theorem 8).
- For $\mathcal{C}_p$ (Theorem 6) and for copulas with fractal support of Hausdorff dimension $s \in (1, 2)$ (Theorem 2), they prove maximal convex lineability (existence of $\mathfrak{c}$ linearly independent copulas whose convex hull stays inside the family) using ordinal sums indexed by almost-disjoint subsets of $\mathbb{N}$ and mutually singular self-similar invariant measures, respectively. However, the uniform closure of those convex hulls is not controlled, leaving convex spaceability open.

## Sources

- Enrique de Amo, Juan Fernández-Sánchez, David García-Fernández, and Manuel Úbeda-Flores, *Convex lineability in copula and quasi-copula sets*, arXiv:2602.06918v1 (Feb 2026) / *Mediterranean Journal of Mathematics* (May 2026), Abstract, Section 2.2 (Definition 4), Section 3.4 (Theorem 6), and Section 4 (Conclusion). [https://arxiv.org/abs/2602.06918](https://arxiv.org/abs/2602.06918)
