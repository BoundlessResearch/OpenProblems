# Is there a single-exponential $2^{O(k)}\cdot n^{O(1)}$ algorithm for uniform cluster vertex splitting (UCEVS and UCIVS)?

## Question

A uniform cluster graph is a $P_3$-free graph in which every clique (connected component) has the same size. In Uniform Cluster Inclusive Vertex Splitting (UCIVS, resp. Exclusive, UCEVS), a vertex may be replaced by two **non-adjacent** copies whose neighbourhoods union to (resp. partition) its neighbourhood (matching Definition 2/3 of Gaikwad–Kumar–Maity and `G'.adj v.castSucc (Fin.last n) = false` in `Statement.lean`; note Fig. 4's caption in arXiv:2404.10023v3 loosely says "optionally connect to each other"). Given a graph $G$ and parameter $k$, decide whether at most $k$ such splits turn $G$ into a uniform cluster graph. Is there an algorithm running in time $2^{O(k)}\cdot n^{O(1)}$ for both UCEVS and UCIVS?

`Statement.lean` formalizes this as a conjunction requiring uniform deterministic Word-RAM algorithms for both UCEVS and UCIVS, with word size $w = d\cdot\lfloor\log_2(|x|+n+k+2)\rfloor + c\cdot k + 8 = \Theta(\log n + k)$ (so $2^{ck}$ memory is always addressable, and step counters $T = c\cdot 2^{ck}\cdot (n+1)^d$ fit in a single $w$-bit word for $c \le 256$ or $O(1)$ words for arbitrary constant $c$), quantifying over all $k \in \mathbb{N}$ (including the trivial $k = 0$ boundary).

## Known

Ajinkya Gaikwad, Hitendra Kumar, and Soumen Maity ("Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023v3, February 2025; FCT 2025, LNCS, DBLP: `conf/fct/GaikwadKM25`, with a 2026 *Theoretical Computer Science* listing) give $k^{O(k)}\cdot n^{O(1)}=2^{O(k\log k)}\cdot n^{O(1)}$ FPT algorithms for UCEVS and UCIVS (building on Misra, Mittal, Saurabh, and Thakkar, ISAAC 2023). In **Section 1.1 ("Our Results")**, they write verbatim: *"Our kernel also provides $k^{\mathcal{O}(k)}\cdot n^{\mathcal{O}(1)}$ time algorithm but it remains an open problem whether it can be improved to $2^{\mathcal{O}(k)}\cdot n^{\mathcal{O}(1)}$. Note that a similar question is also open for Cluster Vertex Splitting."*

Checked 2025–2026 follow-up literature—including Gaikwad et al. (ICTCS 2026, CEUR-WS Vol. 4269 / arXiv:2510.26938), Bentert, Drange, and Haugen (SOFSEM 2026, arXiv:2505.05213v2), Faisal N. Abu-Khzam and Sergio Thoumi (2025, arXiv:2506.06044v2), and Jana, Roy, and Sandeep (2026, arXiv:2607.13517)—does not resolve single-exponential FPT for UCEVS or UCIVS as of December 2026. This is distinct from CS-E-DM-0027 (bicluster editing with vertex splitting kernel) and CS-E-DM-0004 (cluster LP integrality gap for correlation clustering).

## Sources

- [Parameterized Algorithms for Editing to Uniform Cluster Graph (FCT 2025 / arXiv:2404.10023)](https://arxiv.org/abs/2404.10023)
- [Inclusive and Exclusive Vertex Splitting into Specific Graph Classes: NP Hardness and Algorithms (ICTCS 2026, CEUR-WS Vol. 4269 / arXiv:2510.26938)](https://arxiv.org/abs/2510.26938)
- [Overlapping Biclustering (SOFSEM 2026 / arXiv:2505.05213)](https://arxiv.org/abs/2505.05213)
- [On the Complexity of Claw-Free Vertex Splitting (arXiv:2506.06044)](https://arxiv.org/abs/2506.06044)
- [Hardness of Vertex Splitting: Cographs, Chordal Graphs, and Beyond (arXiv:2607.13517)](https://arxiv.org/abs/2607.13517)
