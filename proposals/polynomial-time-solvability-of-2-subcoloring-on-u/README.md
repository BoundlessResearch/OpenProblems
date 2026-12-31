# Polynomial-Time Solvability of 2-Subcoloring on Unit Disk Graphs of Height at Most 1

## Question

A **$2$-subcoloring** of a finite simple undirected graph $G = (V, E)$ is a partition of $V$ into two color classes $V_0 \sqcup V_1$ such that each class induces a disjoint union of cliques (equivalently, contains no induced path $P_3$ on three vertices).

A **unit disk** in $\mathbb{R}^2$ has diameter $1$ (radius $1/2$), so two disks centered at $p, q \in \mathbb{R}^2$ intersect iff $d(p, q) \le 1$. For $h > 0$, a unit disk graph $G$ has **height at most $h$** if it admits a disk representation whose centers all lie in the horizontal strip $\mathbb{R} \times [0, h]$.

**Open Problem (`LIPIcs.MFCS.2025.74`, Section 4 / `arXiv:2506.19452v1`):** Is `2-Subcoloring` polynomial-time solvable (equivalently, $\mathrm{NP}$-complete) on unit disk graphs of height at most $1$?

## Known

From the source abstract (arXiv:2506.19452):

> "A subcoloring of a graph is a partition of its vertex set into subsets (called colors), each inducing a disjoint union of cliques."


- Marin and Watrigant (`LIPIcs.MFCS.2025.74`, Theorem 6) gave a polynomial-time $3$-approximation algorithm for Subcoloring on unit disk graphs (given their disk representation) running in $O(nm)$ time, partitioning the plane into three strip families.
- Theorem 7 of the same paper proves that `2-Subcoloring` is $\mathrm{NP}$-complete on triangle-free unit disk graphs and on unit disk graphs of bounded height (in particular, co-comparability graphs contain unit disk graphs of height $\sqrt{3}/2$, and `3-Subcoloring` is $\mathrm{NP}$-complete on co-comparability graphs, resolving Broersma et al., 2002); consequently, `k-Subcoloring` on unit disk graphs cannot be approximated within $3/2 - \varepsilon$ in polynomial time unless $\mathrm{P} = \mathrm{NP}$.
- As noted in Section 4 (`LIPIcs.MFCS.2025.74`), a polynomial-time algorithm for `2-Subcoloring` on unit disk graphs of height at most $1$ would yield a $2$-approximation algorithm for Subcoloring on general unit disk graphs via strip decomposition.
- In follow-up work, Marin and Watrigant (`arXiv:2604.26533` / `LIPIcs.ESA.2026.137`) obtained a $2^{\tilde{O}(n^{2/3})}$-time algorithm on unit disk graphs while leaving the height-$1$ (and general unit disk) polynomial-time vs. $\mathrm{NP}$-hardness question open.

## Sources

- Léo Marin and Rémi Watrigant, "Subcoloring of (Unit) Disk Graphs", 50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025), LIPIcs Vol. 345, Article 74, [arXiv:2506.19452v1](https://arxiv.org/abs/2506.19452), Jun 24, 2025, Sections 2–4 and 6.
- Léo Marin and Rémi Watrigant, "Small Independent Sets versus Small Separator in Geometric Intersection Graphs", ESA 2026, LIPIcs Vol. 377, Article 137, [arXiv:2604.26533](https://arxiv.org/abs/2604.26533), Apr 29, 2026.
