# ∀∃ℝ-Completeness of Planar Area-Universality

## Question

A plane graph $G$ (a simple connected planar graph equipped with a combinatorial planar embedding and designated outer face) is *area-universal* if for every assignment of strictly positive real target areas $A(f) > 0$ to its bounded inner faces $f$, there exists a combinatorially equivalent straight-line planar drawing of $G$ in $\mathbb{R}^2$ in which each bounded face $f$ has Euclidean area equal to $A(f)$.
Let $\textsc{Area Universality}$ be the decision problem asking whether a given plane graph $G$ is area-universal.

Conjecture 1 of Dobbins, Kleist, Miltzow, and Rzążewski (`arXiv:1712.05142v3`, Section 1):
Is $\textsc{Area Universality}$ complete for the complexity class $\forall \exists \mathbb{R}$ (polynomial-time many-one inter-reducible with deciding sentences $\forall Y \in \mathbb{R}^m \exists X \in \mathbb{R}^n : \varphi(X, Y)$ over the real numbers)?

## Known

From the source abstract (arXiv:1712.05142):

> "Exhibiting a deep connection between purely geometric problems and real algebra, the complexity class $\exists \mathbb{R}$ plays a crucial role in the study of geometric problems."


- **Membership in $\forall \exists \mathbb{R}$**: Because combinatorial equivalence, straight-line non-crossing, and signed face areas are expressible by quantifier-free real polynomial equations and strict inequalities in vertex coordinates, $\textsc{Area Universality} \in \forall \exists \mathbb{R}$ (and hence is decidable in $\mathrm{PSPACE}$ / $\mathrm{EXPTIME}$).
- **Completeness for related variants**: Dobbins, Kleist, Miltzow, and Rzążewski (`arXiv:1712.05142v3`) introduced $\forall \exists \mathbb{R}$ and supported the conjecture by proving $\exists \mathbb{R}$- and $\forall \exists \mathbb{R}$-completeness for two variants of area-universality, while leaving the standard planar straight-line problem open.
- **Graph-class progress through January 2026**: Subsequent studies characterized area-universality in special classes such as triangulations and accordion graphs (Kleist, `arXiv:1808.10864v2`) as well as outerplanar graphs in rectangular layouts (Suthar, Raveena, and Shekhawat, `arXiv:2601.13781v1`, January 2026).
- **Status through December 2026**: Searches across arXiv and computational geometry literature through December 2026 confirm that $\forall \exists \mathbb{R}$-completeness (and even $\mathrm{NP}$-hardness or $\exists \mathbb{R}$-hardness) of planar $\textsc{Area Universality}$ remains open.

## Sources

- Michael G. Dobbins, Linda Kleist, Tillmann Miltzow, and Paweł Rzążewski, *Completeness for the Complexity Class $\forall \exists \mathbb{R}$ and Area-Universality*, [`arXiv:1712.05142v3`](https://arxiv.org/abs/1712.05142) (v3 November 2021; Abstract and Section 1, Conjecture 1).
- Linda Kleist, *On the Area-Universality of Triangulations*, [`arXiv:1808.10864v2`](https://arxiv.org/abs/1808.10864) (2018).
- Ravi Suthar, Raveena, and Krishnendra Shekhawat, *Area-universality in Outerplanar Graphs*, [`arXiv:2601.13781v1`](https://arxiv.org/abs/2601.13781) (January 2026).
