# Is $\sqrt{\operatorname{tr}(A+B)}\ge\sqrt{\operatorname{tr}(A)}+\sqrt{\operatorname{tr}(B)}$ for all non-collinear finite planar sets? (the discrete Brunn–Minkowski conjecture for triangulations)

## Question

For a finite set $A\subset\mathbb R^2$ that is not collinear let $\operatorname{tr}(A)$ be the number of triangles in any triangulation of $A$ (a triangulation of the convex hull $[A]$ with vertex set $A$), so that $\operatorname{tr}(A)=b+2i-2$, where $b$ and $i$ are the numbers of points of $A$ on the boundary and in the interior of $[A]$. Is it true that for all finite non-collinear $A,B\subset\mathbb R^2$, with $A+B=\{a+b:a\in A,\ b\in B\}$, $$\operatorname{tr}(A+B)^{1/2}\ge\operatorname{tr}(A)^{1/2}+\operatorname{tr}(B)^{1/2}?$$

## Known

Böröczky, Matolcsi, Ruzsa, Santos and Serra (Discrete Comput. Geom. 64 (2020), arXiv:1812.04117) state this as Conjecture 1 and prove it if $[A]=[B]$, if $B=A\cup\{b\}$, if $|B|=3$, and if neither set has interior points; an earlier note of Böröczky and Hoffman (arXiv:1311.0531) proved three special cases. The conjecture is the planar analogue of the Brunn–Minkowski inequality with volume replaced by $\operatorname{tr}$; the paper notes that plain cardinality admits no such inequality (only weaker bounds of Gardner–Gronchi and Freiman type). It is different from Ruzsa's 2006 conjecture on $|A+B|^{1/k}$ for subsets of $\mathbb Z^k$, which van Hintum, Keevash and Tiba treat in arXiv:2306.13225, and from the site's measure-theoretic Brunn–Minkowski problems MATH-AN-PR-0037 and MATH-AN-PR-0038, which concern even log-concave measures. arXiv searches in December 2026 (title and abstract queries on the discrete Brunn–Minkowski inequality and triangulations) and a web search found no proof of the general conjecture. A numerical check by the curator found no counterexample among about 183000 random pairs of small lattice sets (coordinates up to 5, at most 9 points) and 20000 pairs of larger ones (coordinates up to 12, up to 25 points).

In the primary source ([arXiv:1812.04117](https://arxiv.org/abs/1812.04117)), the authors state verbatim: "For a set $A$ of points in the plane, not all collinear, we denote by ${\rm tr}(A)$ the number of triangles in any triangulation of $A$; that is, ${\rm tr}(A) = 2i+b-2$ where $b$ and $i$ are the numbers of points of $A$ in the boundary and the interior of $[A]$."

## Sources

- [Triangulations and a discrete Brunn-Minkowski inequality in the plane](https://arxiv.org/abs/1812.04117)
- [A note on triangulations of sum sets](https://arxiv.org/abs/1311.0531)
- [On Ruzsa's discrete Brunn-Minkowski conjecture](https://arxiv.org/abs/2306.13225)
