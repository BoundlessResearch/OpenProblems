# Does Euclidean Cable Steiner Tree in the plane admit a PTAS, or is it APX-hard?

## Question

Following Bartlmae (`arXiv:2611.24611v1`, Definition 5), an instance of Euclidean Cable Steiner Tree in $\mathbb{R}^2$ is a finite collection of pairwise disjoint cables in $\mathbb{R}^2$, each a connected union of finitely many line segments (with at least two cables as a non-degeneracy convention, and with rational/integer-rounded segment endpoints of polynomial bit length per §2 as a computational discretization convention). A feasible solution is a finite set of added line segments, possibly meeting at Steiner points, that together with the cables forms a connected network; the cost is the total Euclidean length of the added segments.

Does Euclidean Cable Steiner Tree in $\mathbb{R}^2$ admit a polynomial-time approximation scheme (PTAS), i.e., for every $\varepsilon > 0$ a polynomial-time algorithm returning a feasible solution of cost at most $(1 + \varepsilon)\,\mathrm{OPT}$, or is it $\mathsf{APX}$-hard?

## Known

Bartlmae ("Inapproximability of Euclidean Steiner Tree", `arXiv:2611.24611v1`, Definition 5, Corollary 20, and Section 6.1) proves that Euclidean Cable Steiner Tree is $\mathsf{APX}$-hard in $\mathbb{R}^d$ for every fixed $d \ge 3$ (Corollary 20), answering negatively for $d \ge 3$ a question of Bartlmae, Jünger, and Langetepe (`arXiv:2412.07046`; WAOA 2026), who gave a planar PTAS when the terminals consist of one line and points and asked whether it extends to segment terminals. At the end of Section 6.1, Bartlmae writes verbatim: *"It remains open whether Euclidean Cable Steiner Tree is APX-hard in the plane or admits a PTAS."* For point terminals, Euclidean Steiner Tree admits a PTAS in every fixed dimension (Arora).

This record takes the PTAS side of the dichotomy; $\mathsf{APX}$-hardness in the plane would refute it. Literature checks in December 2026 confirm the planar case remains open. Related site entries (different problems): uniqueness of Euclidean Steiner trees (`CS-B-ROUT-0023`) and metric Steiner tree below $\ln 4$ (`CS-F-ALG-0058`).

## Sources

- [Bartlmae, Inapproximability of Euclidean Steiner Tree (arXiv:2611.24611v1)](https://arxiv.org/abs/2611.24611)
- [Bartlmae, Jünger & Langetepe, Planar PTAS for Line-and-Point Steiner Tree (arXiv:2412.07046; WAOA 2026)](https://arxiv.org/abs/2412.07046)
