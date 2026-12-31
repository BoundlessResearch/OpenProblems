# Sufficiency of Chapman-Siebenmann Conditions for Manifold Z-Compactification

## Question

Let $M^n$ be an open (noncompact, boundaryless) topological $n$-manifold, with a cofinal nested sequence $N_1 \supseteq N_2 \supseteq \cdots$ of clean neighborhoods of infinity. Are the three non-$\pi_1$-stability conditions of the Chapman–Siebenmann / Manifold Completion framework—namely:

1. $M$ is inward tame;
2. the projective end obstruction $\sigma_\infty(M) \in \varprojlim \widetilde{K}_0(\mathbb{Z}[\pi_1(N)])$ vanishes; and
3. the derived-limit torsion obstruction $\tau_\infty(M) \in \varprojlim^1 \mathrm{Wh}(\pi_1(N))$ vanishes—

sufficient for $M^n$ to admit a finite-dimensional $\mathcal{Z}$-compactification $\overline{M} = M \sqcup Z$ (a compact metric ANR containing $Z$ as a $\mathcal{Z}$-set)? In particular, does this hold in dimensions $n \ge 5$ (and which cases hold or fail in dimension $n = 4$)?

## Known

- **Necessary conditions and Hilbert cube vs. polyhedral behavior:** By Chapman and Siebenmann (1976), inward tameness together with $\sigma_\infty = 0$ and $\tau_\infty = 0$ is necessary and sufficient for a Hilbert cube manifold to admit a $\mathcal{Z}$-compactification. For finite-dimensional open manifolds, these three conditions are known to be necessary for $\mathcal{Z}$-compactifiability. Guilbault (2001) showed that the corresponding conditions are *not* sufficient for arbitrary low-dimensional polyhedra, whereas Ferry (2000) proved a stable positive result for finite-dimensional polyhedra.
- **Completability and stabilized sufficiency:** Gu and Guilbault (2020, Theorem 1.2) proved that if an open $n$-manifold $M^n$ ($n \ge 5$) satisfies inward tameness, $\sigma_\infty(M) = 0$, and $\tau_\infty(M) = 0$, then $M^n \times I$ ($I = [-1, 1]$) is completable (and in particular admits a $\mathcal{Z}$-compactification). By contrast, genuine manifold completion without crossing with $I$ (for $n \neq 4, 5$) additionally requires peripheral $\pi_1$-stability at infinity.
- **Conditional destabilization criteria (Gu 2023/2026):** Given a manifold completion or compact ANR $\mathcal{Z}$-compactification $W = (M \times I) \sqcup Z$ with central slice $X = \overline{M \times \{0\}}^{\,W}$ and $Z_0 = X \cap Z$, Gu proves that $X$ is a $\mathcal{Z}$-compactification of $M$ whenever there exists a neighborhood retraction $r : U \to U \cap X$ near $Z_0$ sending $U - Z$ into $M \times \{0\}$ (Theorem 1.5), and $Z_0$ is collared in $X$ under a product-compatible splitting of $Z$ (Theorem 1.4). However, an abstract product splitting $Z \cong A \times I$ does not suffice without ambient compatibility with the marked middle slice $M \times \{0\}$, and producing such compatibility for arbitrary stabilized completions remains unresolved.
- **Boundaryless $\mathcal{Z}$-compactifiable manifolds that are not pseudo-collarable:** Answering a question of Guilbault and Tinsley, Gu constructs for every $n \ge 6$ a connected one-ended open PL $n$-manifold $M^n$ admitting a finite-dimensional compact ANR $\mathcal{Z}$-compactification $M \sqcup Z$ that is not pseudo-collarable (and whose $\mathcal{Z}$-boundary $Z$ is necessarily non-ANR). Furthermore, in a companion August 2026 preprint, Gu proves that the non-desuspendable Kwasik–Schultz open $4$-manifolds $M_\alpha$ admit finite-dimensional $\mathcal{Z}$-compactifications (with non-ANR integral homology $3$-manifold $\mathcal{Z}$-boundaries), settling that specific $n = 4$ test family while leaving the general sufficiency problem (Question 1.2) open.
- **Lean 4 formalization note:** Not staged in Lean 4 because Mathlib (`v4.36.0`) currently lacks topological manifold completions, metric ANR / $\mathcal{Z}$-set theory, projective class groups $\widetilde{K}_0(\mathbb{Z}[\pi])$, Whitehead groups $\mathrm{Wh}(\pi)$, and inverse-limit obstructions $\varprojlim^1$.

In the primary source ([arXiv:2312.02527](https://arxiv.org/abs/2312.02527)), the authors state verbatim: "Although the corresponding conditions are known to be necessary for a manifold $M^n$ to admit a $\Z$-compactification, it remains open whether they are sufficient."

## Sources

- Shijie Gu, *On $\mathcal{Z}$-Compactifiability of Manifolds*, arXiv:2312.02527v3 (2023, revised August 2026), Question 1.2, Theorems 1.1–1.5, Remark 3.2: https://arxiv.org/abs/2312.02527
- Shijie Gu, *Kwasik–Schultz manifolds are $\mathcal{Z}$-compactifiable*, arXiv:2608.24416 (August 2026): https://arxiv.org/abs/2608.24416
- Shijie Gu and Craig R. Guilbault, *Compactifications of manifolds with boundary*, J. Topol. Anal. 12 (2020), no. 4, 1073–1101.
- T. A. Chapman and L. C. Siebenmann, *Finding a boundary for a Hilbert cube manifold*, Acta Math. 137 (1976), no. 3–4, 171–208.
