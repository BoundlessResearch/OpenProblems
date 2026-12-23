# Does the canonical LP relaxation for maximum independent set of axis-parallel rectangles have integrality gap $O(1)$?

## Question

For a finite family $\mathcal R$ of closed axis-parallel rectangles, the canonical LP maximizes $\sum_{R\in\mathcal R}x_R$ subject to $x\ge0$ and $\sum_{R\ni p}x_R\le1$ for every point $p$ of the plane. Is there a constant $C$ such that, for every family, the LP optimum is at most $C$ times the maximum number of pairwise disjoint rectangles in the family?

## Known

Gálvez, Khan, Mari, Mömke, Reddy and Wiese, "A (2+ε)-Approximation Algorithm for Maximum Independent Set of Rectangles" (arXiv:2106.00623), Introduction, quoted verbatim: "The LP is conjectured to have an integrality gap of O(1) which is a long-standing open problem by itself, with interesting connections to graph theory [14, 16]." Chalermsook and Chuzhoy rounded this LP to obtain an $O(\log\log n)$-approximation, which is the best known upper bound on the gap. Ajwani, Gajjala, Raman and Ray, "Counterexamples to Wegner's Conjecture for Rectangles" (arXiv:2606.17854, June 2026) disprove Wegner's conjecture $\tau\le2\nu-1$ and construct triangle-free families with integrality gap at least $5/2-\varepsilon$, while proving gap at most $3$ on triangle-free families. Gajjala, Raman and Ray, "Guillotine Cuts for Rectangle Packings and Independent Sets" (arXiv:2612.06102, December 2026) give a simpler polynomial-time $(2+\varepsilon)$-approximation, not an LP bound. Related site entry: CS-F-OPT-0029 (is there a PTAS for MISR; a different question). arXiv queries (ti:"independent set" with ti:rectangles; "integrality gap" with rectangles) and a web search in December 2026 found no resolution.

## Sources

- [A (2+ε)-Approximation Algorithm for Maximum Independent Set of Rectangles](https://arxiv.org/abs/2106.00623)
- [Counterexamples to Wegner's Conjecture for Rectangles](https://arxiv.org/abs/2606.17854)
- [Guillotine Cuts for Rectangle Packings and Independent Sets](https://arxiv.org/abs/2612.06102)
