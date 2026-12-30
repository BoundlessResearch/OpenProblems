# Existence of an Edge-Ununfoldable Stacked Polyhedron with Acute-Triangle Faces

## Question

A **stacked polyhedron** in $\mathbb{R}^3$ is a non-self-intersecting simplicial polyhedron obtained by starting from a single tetrahedron and repeatedly gluing a new tetrahedron face-to-face onto an existing triangular boundary face (so that the dual adjacency structure of the glued tetrahedra is a tree). An **edge unfolding** (or net) of a polyhedron is obtained by cutting along a spanning tree of its edges and unfolding its boundary into a single connected, non-overlapping polygon in the plane $\mathbb{R}^2$.

**Open Problem (Demaine, Demaine, Eppstein, and O'Rourke, CCCG 2020, Section 1):** Does there exist an edge-ununfoldable stacked polyhedron whose boundary faces are all **acute** triangles?

## Known

- **Separating the two properties:** In *Acutely Triangulated, Stacked, and Very Ununfoldable Polyhedra* (CCCG 2020, `arXiv:2007.14525`), Demaine, Demaine, Eppstein, and O'Rourke constructed:
  1. a family of topologically convex edge-ununfoldable polyhedra whose faces are all **acute isosceles triangles** (Theorem 3.1, and requiring an unbounded number of pieces in Theorem 5.1); and
  2. a family of edge-ununfoldable **stacked polyhedra** (Theorem 4.2, and requiring an unbounded number of pieces in Theorem 5.2).
- **Obstruction to combining both:** The acute-triangle hat construction of Section 2–3 is not stacked, while the stacked hat construction of Section 4 uses obtuse triangles. Combining both properties—stackedness and all-acute triangular faces—in a single edge-ununfoldable polyhedron remains open.
- **Connection to Dürer's conjecture:** Every convex polyhedron is conjectured (Dürer's conjecture) to have an edge unfolding; stacked polyhedra and acutely triangulated topologically convex polyhedra represent two natural classes just outside convexity where edge-ununfoldability is studied.
- **Lean 4 formalization note:** Staged prose-only; the batch's `TC1380_EdgeUnunfoldableAcuteStackedPolyhedron` parameterized over a free uninterpreted predicate `HasEdgeUnfolding` and omitted the stacked-tetrahedra tree gluing and geometric non-self-intersection axioms from `StackedPolyhedron`.

In the primary source ([arXiv:2007.14525](https://arxiv.org/abs/2007.14525)), the authors state verbatim: "We present new examples of topologically convex edge-ununfoldable polyhedra, i.e., polyhedra that are combinatorially equivalent to convex polyhedra, yet cannot be cut along their edges and unfolded into one planar piece without overlap."

## Sources

- Erik D. Demaine, Martin L. Demaine, David Eppstein, and Joseph O'Rourke, *Acutely Triangulated, Stacked, and Very Ununfoldable Polyhedra*, 32nd Canadian Conference on Computational Geometry (CCCG 2020), pp. 106–113, [`arXiv:2007.14525`](https://arxiv.org/abs/2007.14525) (Section 1, p. 2; Theorems 3.1, 4.2, 5.1, 5.2).
- Erik D. Demaine and Joseph O'Rourke, *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*, Cambridge University Press, 2007, [`doi:10.1017/CBO9780511735172`](https://doi.org/10.1017/CBO9780511735172).
