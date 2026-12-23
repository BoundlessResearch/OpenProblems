# The complexity of the $k$-level in three dimensions: close the gap between $O(nk^{3/2})$ and $nk\cdot2^{\Omega(\sqrt{\log k})}$

## Question

In an arrangement of $n$ (non-vertical, general-position) planes in $\mathbb{R}^3$, a vertex lies on the $k$-level if exactly $k$ of the planes pass strictly below it. Let $f_k(n)$ be the maximum number of $k$-level vertices over all such arrangements of $n$ planes. By point-plane duality this is the maximum number of $k$-sets of $n$ points in $\mathbb{R}^3$. Determine the asymptotic order of $f_k(n)$. This is non-crisp -- the source poses it as "obtain tight asymptotic bounds", not as a specific conjectured exponent -- so the open problem is to close the gap between the best known upper bound $O(nk^{3/2})$ and the best known lower bound $nk\cdot2^{\Omega(\sqrt{\log k})}$.

## Known

Sharir and Ziv, "On the Complexity of the $k$-Level in Arrangements of Pseudoplanes" (arXiv:1903.07196, SoCG 2019), open with the verbatim framing: "A classical open problem in combinatorial geometry is to obtain tight asymptotic bounds on the maximum number of $k$-level vertices in an arrangement of $n$ hyperplanes in $d$ dimensions (vertices with exactly $k$ of the hyperplanes passing below them)." They record that in three dimensions the best known upper bound is $O(nk^{3/2})$ and the best known lower bound is $nk\cdot2^{\Omega(\sqrt{\log k})}$, and prove $O(nk^{5/3})$ for the more general case of pseudoplanes. The dual primal statement is the three-dimensional $k$-set problem. This is distinct from the planar ($2$-dimensional) $k$-set / halving-lines problem already on the site (CS-F-CG-0014), whose bounds are $O(nk^{1/3})$ upper and $ne^{\Omega(\sqrt{\log n})}$ lower; the three-dimensional problem has a different, larger gap. The source does not commit to a conjectured value, so this entry records the known gap rather than a guessed target; closing it is the open problem. A December 2026 arXiv and web search found no improvement of either bound.

## Sources

- [On the Complexity of the k-Level in Arrangements of Pseudoplanes](https://arxiv.org/abs/1903.07196)
