# Existence of Projective 7-Holes in General-Position Sets in the Real Projective Plane

## Question

Let $P$ be a finite set of $N$ points in general position in the real projective plane $\mathbb{R}\mathcal{P}^2$ (meaning no three points of $P$ lie on a common projective line). Following Definition 2 of Balko, Scheucher, and Valtr, a subset $H \subseteq P$ of size $k$ is a **projective $k$-hole** in $P$ if there exists an affine plane $\rho \subset \mathbb{R}\mathcal{P}^2$ (obtained by removing a projective line disjoint from $H$) such that $H$ forms a convex $k$-hole in $\rho$: the points of $H$ are the vertices of a strictly convex $k$-gon in $\rho$ whose convex hull contains no point of $(P \cap \rho) \setminus H$.

Does there exist an integer $N_0$ such that every finite set $P$ of $N \ge N_0$ points in general position in $\mathbb{R}\mathcal{P}^2$ contains a projective $7$-hole?

## Known

Martin Balko, Manfred Scheucher, and Pavel Valtr introduced and systematically studied Erdős–Szekeres-type problems for convex sets and empty polygons in $\mathbb{R}\mathcal{P}^2$ in *Erdős–Szekeres-type problems in the real projective plane* (*SoCG 2022*, `arXiv:2203.07518v2`). In Section 2, they established tight and asymptotic bounds for the projective Erdős–Szekeres number $ES^p(k)$ (Theorem 1) and proved that projective analogs of Horton sets can be constructed of arbitrarily large size without any projective $8$-hole (Theorem 2). In Section 3 (**Conjecture 1**), they conjectured that every sufficiently large general-position point set in $\mathbb{R}\mathcal{P}^2$ contains a projective $7$-hole, leaving the $k = 7$ threshold open.

From the abstract of arXiv:2203.07518: "We consider point sets in the real projective plane $\mathbb{R}P^2$ and explore variants of classical extremal problems about planar point sets in this setting, with a main focus on Erdős--Szekeres-type problems."

## Lean statement

Formalized in [`TC1135.lean`](../../Boundless/Problems/Curated/TC1135.lean) as [`DriveCurated.Batch219.TC1135.ProjectiveSevenHoleConjecture`](../../Boundless/Problems/Curated/TC1135.lean#L70-L73). The file represents projective points in homogeneous coordinates `Fin 3 → ℝ`, encodes collinearity via the $3 \times 3$ determinant [`det3`](../../Boundless/Problems/Curated/TC1135.lean#L35-L38) and general position [`InGeneralPositionRP2`](../../Boundless/Problems/Curated/TC1135.lean#L43-L45), maps affine charts $\rho_w = \mathbb{R}\mathcal{P}^2 \setminus \{\langle w, \cdot \rangle = 0\}$ to $\{x \in \mathbb{R}^3 \mid \langle w, x \rangle = 1\}$ via [`affineProj`](../../Boundless/Problems/Curated/TC1135.lean#L49-L50), and defines [`IsProjectiveKHole`](../../Boundless/Problems/Curated/TC1135.lean#L57-L63) using Mathlib's `convexHull ℝ`. Sanity theorems verify [`det3_basis`](../../Boundless/Problems/Curated/TC1135.lean#L80-L84), determinant alternating/multilinearity laws ([`det3_swap_12`](../../Boundless/Problems/Curated/TC1135.lean#L86-L88), [`det3_swap_01`](../../Boundless/Problems/Curated/TC1135.lean#L90-L92), [`det3_self_left`](../../Boundless/Problems/Curated/TC1135.lean#L94-L96), [`det3_smul_left`](../../Boundless/Problems/Curated/TC1135.lean#L98-L102)), scale invariance [`affineProj_smul`](../../Boundless/Problems/Curated/TC1135.lean#L112-L126), projective distinctness [`inGeneralPositionRP2_not_parallel`](../../Boundless/Problems/Curated/TC1135.lean#L169-L176), and a verified 3-point projective 3-hole witness [`stdTri_inGeneralPosition`](../../Boundless/Problems/Curated/TC1135.lean#L186-L202) and [`stdTri_isProjectiveThreeHole`](../../Boundless/Problems/Curated/TC1135.lean#L205-L248).

## Sources

- [Erdős–Szekeres-type problems in the real projective plane (Balko, Scheucher, Valtr, SoCG 2022, arXiv:2203.07518v2)](https://arxiv.org/abs/2203.07518)
