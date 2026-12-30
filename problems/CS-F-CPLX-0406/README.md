# Is Maximum Independent Set solvable in polynomial time on weakly sparse graphs excluding a fixed planar graph as an induced minor?

## Question

Fix a planar graph $H$ and an integer $t\ge1$. Call a graph weakly sparse (with threshold $t$) if it has no $K_{t,t}$ subgraph. Is there a polynomial-time algorithm that, given a weakly sparse graph $G$ that excludes $H$ as an induced minor and an integer $k$, decides whether $G$ has an independent set of size $k$? Equivalently, is Maximum Independent Set in P on every class of weakly sparse graphs excluding a fixed planar induced minor?

## Known

É. Bonnet and Y. Chang ("Max Independent Set Remains NP-hard when Excluding a Planar Induced Minor (and More)", arXiv:2609.11285v2, November 2026) refute the Gartland–Lokshtanov conjecture by proving MIS NP-hard on graphs excluding the $5\times5$ grid as an induced minor, and show 3-Coloring and Feedback Vertex Set remain NP-hard even on weakly sparse planar-induced-minor-free graphs. Their abstract states that "the complexity of MIS in weakly sparse graphs excluding a planar induced minor remains open" — the residual case of a question of Dallard, Milanič and Štorgel. Bonnet and Hodor earlier showed that treewidth is polynomial in the maximum degree on weakly sparse graphs excluding a planar induced minor, which yields a quasi-polynomial MIS algorithm there but not a polynomial one. A December 2026 search of arXiv (ti:"induced minor" AND ti:"independent set"; abs:"weakly sparse" AND abs:"induced minor") and the web found no resolution. Related site entries, all distinct: CS-F-CPLX-0112 asks whether MIS is quasipolynomial on every planar-induced-minor-free class (no weak sparsity, and quasipolynomial rather than polynomial); the Bonnet–Hickingbotham conjecture asks for a PTAS on every $H$-induced-minor-free class; a related open problem is the special case of twin-width $\le 3$ (a specific class excluding a planar induced minor).

## Sources

- [Max Independent Set Remains NP-hard when Excluding a Planar Induced Minor (and More)](https://arxiv.org/abs/2609.11285)
