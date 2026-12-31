# Polynomial Face-Crossing Bound for Algorithms Finding a Closed Quasigeodesic on a Convex Polyhedron

## Question

A **closed quasigeodesic** on the surface of a convex polyhedron $P \subset \mathbb{R}^3$ is a closed loop that unfolds locally to a straight line at every interior face point and edge crossing, and has surface angle at most $\pi$ on both sides at every vertex it passes through. Let $n$ be the number of vertices of $P$, $\varepsilon > 0$ the minimum curvature at any vertex, $L$ the length of the longest edge, and $\ell$ the minimum distance within a face between a vertex and a non-incident edge (minimum feature size of any face).

**Open Problem (Demaine, Hesterberg, and Ku, SoCG 2020, Section 3, Open Problem 4, p. 33:12):** Is there an algorithm to find a closed quasigeodesic on $P$ passing through a number of faces bounded by a polynomial function of $n$, $\varepsilon$ (i.e., $1/\varepsilon$), $L$, $\ell$ (i.e., $1/\ell$), and perhaps the minimum total angle of a polyhedron vertex? In particular, does the algorithm of Theorem 2.6 already achieve such a bound?

## Known

- **First finite (pseudopolynomial-time) algorithm:** Pogorelov (1949) proved nonconstructively that every convex polyhedron admits at least three simple closed quasigeodesics. Demaine, Hesterberg, and Ku (SoCG 2020, Theorem 2.6) gave the first finite algorithm for finding a closed quasigeodesic on a convex polyhedron, running in $O\!\left(\frac{n^2}{\varepsilon^2} \frac{L}{\ell} b\right)$ time on a pointer machine with $w = \Omega(\lg b)$-bit arithmetic.
- **Implicit vs. explicit face-crossing complexity:** Theorem 2.6 outputs an **implicit** representation consisting of $O(n/\varepsilon)$ vertex-to-vertex paths, each composed of $O(L/(\ell\varepsilon))$ subpaths that traverse prefixes of periodic sequences of $O(n)$ faces. Because a single geodesic ray can repeat a periodic face sequence arbitrarily many times before terminating (as illustrated in Figure 4 of the paper), the total explicit number of face crossings is not known to be polynomially bounded in $(n, 1/\varepsilon, L, 1/\ell)$, though the authors note no counterexample is known for a full geodesic wedge.
- **Relation to polynomial-time simple quasigeodesics:** This question is distinct from the long-standing O'Rourke–Wyman problem (`CS-G-GP-0025`) of computing a *simple* closed quasigeodesic in time polynomial solely in $n$ and the bit-size $b$. Open Problem 4 remains open through December 2026.

In the primary source ([arXiv:2008.00589](https://arxiv.org/abs/2008.00589)), the authors state verbatim: "We present the first finite algorithm to find a closed quasigeodesic on a given convex polyhedron, which is the first positive progress on a 1990 open problem by O'Rourke and Wyman."

## Sources

- Erik D. Demaine, Adam C. Hesterberg, and Jason S. Ku, *Finding Closed Quasigeodesics on Convex Polyhedra*, SoCG 2020, LIPIcs Vol. 164, Article 33, pp. 33:1–33:13, [`LIPIcs.SoCG.2020.33`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol164-socg2020/LIPIcs.SoCG.2020.33/LIPIcs.SoCG.2020.33.pdf) (Theorem 2.6, p. 33:10; Open Problem 4, p. 33:12; also [`arXiv:2008.00589`](https://arxiv.org/abs/2008.00589)).
