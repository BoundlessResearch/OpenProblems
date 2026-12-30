# Non-Overlapping Volcano Edge-Unfolding of Convex Polyhedral Prismatoids

## Question

Let $P = \operatorname{conv}(B \cup A) \subset \mathbb{R}^3$ be a convex polyhedral prismatoid, defined as the convex hull of two convex polygons—a base $B$ in $z = 0$ and a top $A$ in a parallel plane $z = h > 0$. Does every convex polyhedral prismatoid admit a nonoverlapping **volcano** (also called **petal**) edge-unfolding into the plane? Concretely, if we cut no edge of $B$ and unfold every base-incident lateral face outward across its $B$-edge into the $xy$-plane, partition each $A$-fan of top-incident lateral triangles at a base vertex $b_i$ into a clockwise chain joined to the unfolded base face on the left and a counterclockwise chain joined to the unfolded base face on the right, and attach the top $A$ along a single edge of $A$ to one lateral face (splaying all side faces outward around $B$), can this always be done so that all face interiors are pairwise disjoint (forming a simple planar polygon)?

## Known

- Benbernou, Cahn, and O'Rourke (*Unfolding Smooth Prismatoids*, `arXiv:cs/0407063v3`, v1 Jul 2004 / v3 Mar 2015) prove that every $C^2$-smooth prismatoid admits a nonoverlapping volcano unfolding, while noting in the Abstract and Section 6 (`Discussion`) that the polyhedral analogue—whether every convex polyhedral prismatoid has a nonoverlapping volcano edge-unfolding—remains unsolved.
- Special classes of polyhedral prismatoids known to have volcano/petal unfoldings include pyramids, prismoids (Demaine–O'Rourke), topless prismatoids (`arXiv:1205.2048v1`), prismatoids whose non-base faces are nonobtuse triangles with either a triangular base (`arXiv:1205.2048v1`) or a rectangular base (`arXiv:2106.14262v1`), and sufficiently tall prismatoids (`arXiv:2106.14262v1`). However, Bian, Demaine, and Madhukara (`arXiv:2106.14262v1`) give a counterexample showing their nonobtuse-triangle petal-unfolding technique does not directly extend to general quadrilateral bases.
- For the broader problem of *arbitrary* nonoverlapping edge-unfoldings of prismatoids (without restricting to volcano/petal cuts), Radons (*Edge-unfolding nested prismatoids*, `arXiv:2105.00555v3`) proved that every *nested* prismatoid has a nonoverlapping edge-unfolding by combining band and petal cuts, while the non-nested case remains open (`CS-G-GP-0010`). In 2026 (`arXiv:2603.09813`), O'Rourke further discussed band-unfoldings of nested prismatoids, noting that it remains open whether every polyhedral prismatoid admits a petal (volcano) unfolding (note: `arXiv:2603.09813` was withdrawn in v4 on October 27, 2026 due to a counterexample to Lemma 8 in its band-unfolding characterization, though the open question on polyhedral volcano/petal edge-unfoldings remains unaffected).

In the primary source ([arXiv:1205.2048](https://arxiv.org/abs/1205.2048)), the authors state verbatim: "However, we obtain a positive result by excluding the problematical patches."

## Sources

- Nadia Benbernou, Patricia Cahn, and Joseph O'Rourke (2004/2015), *Unfolding Smooth Prismatoids* ([arXiv:cs/0407063v3](https://arxiv.org/abs/cs/0407063)), Abstract and Section 6.
- Joseph O'Rourke (2012), *Unfolding Prismatoids as Convex Patches: Counterexamples and Positive Results*, CCCG 2012 ([arXiv:1205.2048v1](https://arxiv.org/abs/1205.2048)), Section 1.2 and Section 4.
- Vincent Bian, Erik D. Demaine, and Rachana Madhukara (2021), *Edge-Unfolding Prismatoids: Tall or Rectangular Base*, CCCG 2021 ([arXiv:2106.14262v1](https://arxiv.org/abs/2106.14262)).
- Manuel Radons (2021–2024), *Edge-unfolding nested prismatoids* ([arXiv:2105.00555v3](https://arxiv.org/abs/2105.00555)), Section 1.
