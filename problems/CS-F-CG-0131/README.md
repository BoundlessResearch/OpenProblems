# Fine-Grained Time Complexity of $L_\infty$ Hausdorff Distance Under Translations

## Question
Given two finite point sets $P, Q \subset \mathbb{R}^d$ of sizes $|P| = n$ and $|Q| = m$, what is the tight fine-grained time complexity of computing the minimum $L_\infty$ Hausdorff distance between $P$ and $Q$ under translations for arbitrary relationships between $n$ and $m$ in dimension $d \ge 3$? In particular, does there exist an $\tilde{O}(n^{\lceil d/2 \rceil} m^{\lfloor d/2 \rfloor})$-time algorithm?

## Known

From the source abstract (DOI:10.4230/LIPIcs.SoCG.2026.7):

> "To measure the similarity of the shape of point sets, rather than their mere closeness in space, various notions of a Hausdorff distance under translation have been investigated."

Angrick, Buchin, Gokaj et al. (SoCG 2026) showed that for $d = 3$ and $n = m$, conditional lower bounds give $n^{2.25 - o(1)}$, leaving a gap of $n^{0.75 \pm o(1)}$ to the best known $\tilde{O}(n^3)$ upper bound. Settling the exact exponent across all $d \ge 3$ and all size ratios of $n$ and $m$ remains open.

## Sources
- Sebastian Angrick, Kevin Buchin, Geri Gokaj et al., "Computing L∞ Hausdorff Distances Under Translations: The Interplay of Dimensionality, Symmetry and Discreteness", SoCG 2026, LIPIcs Vol. 367, Article 7. https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.7/LIPIcs.SoCG.2026.7.pdf
