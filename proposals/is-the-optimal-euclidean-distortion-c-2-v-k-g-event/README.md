# Is the optimal Euclidean distortion $c_2(V^k/G)$ eventually constant for every compact orthogonal group action?

## Question

Let $G\le O(n)$ be a compact group acting diagonally on $V^k=(\mathbb R^n)^k$, and let $c_2(V^k/G)$ be the optimal Euclidean distortion, i.e. the infimum of distortions $D\ge1$ of a $G$-invariant bilipschitz embedding of the orbit metric space $(V^k/G,\ d([X],[Y])=\inf_{g\in G}\lVert gX-Y\rVert_F)$ into a Hilbert space. The sequence $k\mapsto c_2(V^k/G)$ is nondecreasing. Is it eventually constant, i.e. is there $K_0$ with $c_2(V^k/G)=c_2(V^{K_0}/G)$ for all $k\ge K_0$?

## Known

Anderson (Bilipschitz Polarization of Orthogonal Quotients, arXiv:2612.00493v1, 30 Nov 2026, math.MG) proves a metric analogue of Weyl's polarization theorem: Theorem 3.3 shows $c_2(V^k/G)$ increases to a finite limit, and a bilipschitz embedding for sufficiently many copies yields one for any larger number with bounded distortion overhead. Exact eventual constancy is stated as open in Remark 3.5: whether eventual constancy holds for every compact orthogonal action is open. The finite-group case is understood. Related site entries: the max-filter-bank bilipschitz question for infinite compact $G\le O(d)$ (MATH-AN-AN-0060) and Ulam-type distortion in retrieval (CS-E-IR-0023) ask different questions. arXiv searches in December 2026 found no resolution. CAVEAT (Lean): the supplied `CompactOrthogonalGroup` omitted a closedness/compactness condition; the formalisation here adds an `is_closed` field so that `Goal` quantifies over genuinely compact subgroups of $O(n)$, matching the source.

In the primary source ([arXiv:2612.00493](https://arxiv.org/abs/2612.00493)), the authors state verbatim: "We prove a metric analogue of Weyl's polarization theorem for compact orthogonal group actions."

## Sources

- [Bilipschitz Polarization of Orthogonal Quotients](https://arxiv.org/abs/2612.00493)
