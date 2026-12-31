# Subexponential Canonical Form Algorithm for Random Alternating Matrix Spaces

## Question

Let $\Lambda(n, q)$ denote the linear space of $n 	imes n$ alternating matrices over the finite field $\mathbb{F}_q$. Two $m$-dimensional subspaces $\mathcal{A}, \mathcal{B} \le \Lambda(n, q)$ are *isometric* if there exists $T \in \mathrm{GL}(n, q)$ such that $T^t \mathcal{A} T = \mathcal{B}$. Consider the linear-algebraic Erdős–Rényi random model in which an $m$-dimensional subspace $\mathcal{A} \le \Lambda(n, q)$ is chosen uniformly at random (with $m = \Theta(n)$).

Does there exist a canonical form algorithm for random alternating matrix spaces running in subexponential time $q^{o(n^2)}$ (in particular, matching the $q^{O(n)}$ average-case complexity known for isometry testing) that succeeds on all but a vanishing fraction of instances?

## Known

From the source abstract (arXiv:2409.12457):

> "Left-right and conjugation actions on matrix tuples have received considerable attention in theoretical computer science due to their connections with polynomial identity testing, group isomorphism, and tensor isomorphism."


- Testing isometry of alternating matrix spaces (`AltMatSpIso`) is tightly connected to the Group Isomorphism problem for $p$-groups of class $2$ and exponent $p$ via the Baer correspondence, and to tensor isomorphism.
- For random graphs, efficient canonical form algorithms have been known since Babai, Erdős, and Selkow (1980) and Babai and Kučera (1979).
- For random $m$-dimensional alternating matrix spaces with $m = \Theta(n)$, Li and Qiao (FOCS 2017) gave an average-case isometry testing algorithm running in $q^{O(n)}$ time for all but a $q^{-\Omega(n)}$ fraction of inputs, and Brooksbank, Li, Qiao, and Wilson (ESA 2020) simplified and improved the isometry testing algorithm both theoretically and practically.
- While Qiao and Sun (FOCS 2024, arXiv:2409.12457) obtained polynomial-time canonical forms for matrix *tuples* under left-right and conjugation actions, no canonical form algorithm for random alternating matrix *spaces* under isometry is known even in time $q^{o(n^2)}$.

## Sources

- Peter A. Brooksbank, Yinan Li, Youming Qiao, and James B. Wilson, *Improved Algorithms for Alternating Matrix Space Isometry: From Theory to Practice*, ESA 2020, LIPIcs Vol. 173, Section 1 (p. 26:3): "An immediate open problem is to examine whether our isometry testing algorithm can be strengthened to a canonical form algorithm for random alternating matrix spaces." [https://drops.dagstuhl.de/storage/00lipics/lipics-vol173-esa2020/LIPIcs.ESA.2020.26/LIPIcs.ESA.2020.26.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol173-esa2020/LIPIcs.ESA.2020.26/LIPIcs.ESA.2020.26.pdf)
