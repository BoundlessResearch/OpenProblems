# Strong SetIntersection conjecture: must a data structure reporting $F_i\cap F_j$ in $O(T+\mathrm{out})$ time use $\tilde\Omega(N^2/T)$ space?

## Question

Preprocess a family $F=(F_1,\dots,F_m)$ of finite sets with total size $N=\sum_i|F_i|$ into a data structure using $S(N)$ words so that a query $(i,j)$ reports all elements of $F_i\cap F_j$. Conjecture: on a word RAM with $\Theta(\log N)$-bit words, every data structure with worst-case query time $O(T(N)+|F_i\cap F_j|)$ satisfies $S(N)=\tilde\Omega(N^2/T(N))$, i.e. $S(N)\,T(N)\ge N^2/\mathrm{polylog}(N)$ for all large $N$. Is the conjecture true?

## Known

Goldstein, Kopelowitz, Lewenstein and Porat (Conditional Lower Bounds for Space/Time Tradeoffs, WADS 2017, arXiv:1706.05847) state "Conjecture 4. Strong SetIntersection Conjecture. Any data structure for the SetIntersection problem that answers queries in O(T + op) time, where op is the size of the output of the query, must use S = Ω̃(N²/T) space", prove that the Strong 3SUM-Indexing conjecture implies it (Theorem 2), and use it for conditional lower bounds (e.g. edge triangles reporting). Goldstein, Lewenstein and Porat (On the Hardness of Set Disjointness and Set Intersection with Bounded Universe, arXiv:1910.00831) restate it. The bound is proved unconditionally only in the pointer-machine model (Afshani and Nielsen, Data Structure Lower Bounds for Document Indexing Problems, ICALP 2016, arXiv:1604.06264); on the word RAM it is open. The Alman–Vassilevska Williams refutation of the 3SUM and APSP hypotheses (arXiv:2610.06783) gives structures for dense instances and does not touch this conjecture. Related entries: the separate Strong SetDisjointness conjecture for the decision version, $S=\tilde\Omega(N^2/T^2)$ (CS-F-CPLX-0257), and the 3SUM-Indexing conjecture (CS-F-ALG-0074). arXiv searches (titles with "set intersection"; abstracts with SetIntersection, or set intersection with data structure and space) and a web search in December 2026 found no proof or refutation.

## Sources

- [Conditional Lower Bounds for Space/Time Tradeoffs](https://arxiv.org/abs/1706.05847)
- [On the Hardness of Set Disjointness and Set Intersection with Bounded Universe](https://arxiv.org/abs/1910.00831)
- [Data Structure Lower Bounds for Document Indexing Problems](https://arxiv.org/abs/1604.06264)
