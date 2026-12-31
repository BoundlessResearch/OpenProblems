# Deterministic O*(c^k) (c < 3) Fixed-Parameter Algorithm for Pseudoforest Deletion

## Question

A graph is a **pseudoforest** if each of its connected components contains at most one cycle (equivalently, $|E(C)| \le |V(C)|$ for every connected component $C$, or $|E(S)| \le |S|$ for every vertex subset $S$). In the **Pseudoforest Deletion** problem, given an undirected graph $G = (V, E)$ and a non-negative integer parameter $k$, decide whether there exists a vertex subset $S \subseteq V$ of size $|S| \le k$ such that $G - S$ is a pseudoforest.

Does there exist a **deterministic** fixed-parameter tractable (FPT) algorithm solving Pseudoforest Deletion in $O^\star(c^k)$ time (in the RAM model, hiding factors polynomial in $n$) for some constant $c < 3$? (Relatedly, can a different Cut & Count algorithm improve the randomized bound from $O^\star(2.85^k)$ to $O^\star(2.7^k)$?)

## Known

From the source abstract (arXiv:2611.15024):

> "Enumerating all inclusion-minimal solutions is a powerful approach to designing fixed-parameter tractable (FPT) algorithms."


- **Best known deterministic vs. randomized FPT bounds:** Philip, Rai, and Saurabh (*SIAM J. Discrete Math.* 2018) gave an $O^\star(7.56^k)$ algorithm. Bodlaender, Ono, and Otachi (*Discrete Appl. Math.* 2018) improved this to a **deterministic** $O^\star(3^k)$-time algorithm. Gowda, Lonkar, Panolan, Patel, and Saurabh (ISAAC 2020, `arXiv:2009.13949v1`) obtained a **randomized** $O^\star(2.85^k)$-time algorithm by adapting Li and Nederlof's bounded-average-degree Cut & Count framework (SODA 2020 / *ACM Trans. Algorithms* 2022), leaving deterministic $O^\star(c^k)$ for $c < 3$ open.
- **2020--2026 developments on generalized pseudoforest deletion:** Sheng (`arXiv:2011.12500v1`; *Theor. Comput. Sci.* 2023) solved general $r$-Pseudoforest Deletion in $O^\star((10k)^k)$ time independent of $r$. Saito and Tamura (`LIPIcs.IPEC.2026.25`, `arXiv:2611.15024v1`, Nov. 2026) introduce $k$-product lists to solve diverse and constrained variants of $r$-Pseudoforest Deletion (with larger exponential bases), while confirming that deterministic $O^\star(3^k)$ (Bodlaender et al. 2018) and randomized $O^\star(2.85^k)$ (Gowda et al. 2020) remain the fastest exact FPT bounds for Pseudoforest Deletion. Chandrasekaran, Chekuri, and Kulkarni (`arXiv:2503.08828v1`, ICALP 2025) study approximation algorithms for Graph Density Deletion rather than exact parameterized algorithms.
- **Contrast with Feedback Vertex Set:** For classic Feedback Vertex Set, Iwata and Kobayashi (*Algorithmica* 2021) gave a deterministic $O^\star(2.7^k)$ algorithm matching the randomized $O^\star(2.7^k)$ algorithm of Li and Nederlof (2022), whereas breaking $O^\star(3^k)$ deterministically for Pseudoforest Deletion remains open.
- **Lean 4 formalization note:** Staged prose-only; the supplied the mathematical statement (`tc1360_pseudoforest_det_lt3_open`) relies on an unverified external `MachineModel.WordRAM` definition (while a 1-tape deterministic Turing machine cannot substitute faithfully because quadratic simulation overhead maps $c^k$ with $c = 2.9$ to $8.41^k > 3^k$, and $w = O(\log n)$ word size cannot index $2^k$ memory for $k \gg \log n$).

## Sources

- Kishen N. Gowda, Aditya Lonkar, Fahad Panolan, Vraj Patel, and Saket Saurabh, *Improved FPT Algorithms for Deletion to Forest-Like Structures*, 31st International Symposium on Algorithms and Computation (ISAAC 2020), LIPIcs Vol. 181, Article 34, pp. 34:1--34:16, DOI [`10.4230/LIPIcs.ISAAC.2020.34`](https://doi.org/10.4230/LIPIcs.ISAAC.2020.34), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.34/LIPIcs.ISAAC.2020.34.pdf), [`arXiv:2009.13949v1`](https://arxiv.org/abs/2009.13949).
- Hans L. Bodlaender, Hirotaka Ono, and Yota Otachi, *A faster parameterized algorithm for pseudoforest deletion*, *Discrete Applied Mathematics* 236 (2018), pp. 42--56, DOI [`10.1016/j.dam.2017.10.018`](https://doi.org/10.1016/j.dam.2017.10.018).
- Rin Saito and Yuma Tamura, *$k$-Product Lists for (Generalized) Feedback Vertex Sets: A Tool for Designing FPT Algorithms*, IPEC 2026 (`LIPIcs.IPEC.2026.25`), [`arXiv:2611.15024v1`](https://arxiv.org/abs/2611.15024) (Nov. 2026).
- Bin Sheng, *Solving the $r$-pseudoforest Deletion Problem in Time Independent of $r$*, [`arXiv:2011.12500v1`](https://arxiv.org/abs/2011.12500) (Nov. 2020; *Theoretical Computer Science* 953, 2023).
