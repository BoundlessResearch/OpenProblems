# Can a maximum-weight triangle-free 2-matching be found in polynomial time?

## Question

Let $G = (V, E, w)$ be a **simple undirected** graph (no self-loops or parallel edges; note that for non-simple graphs, weighted triangle-free 2-matching is solvable in polynomial time by Cornuéjols and Pulleyblank) with non-negative **rational** edge weights $w: E \to \mathbb{Q}_{\ge 0}$. A triangle-free 2-matching of $G$ is a spanning subgraph of maximum degree at most $2$ that contains no triangle ($C_3$). The Maximum-Weight Triangle-free 2-Matching problem (WTF2M) asks for a triangle-free 2-matching of maximum total weight. Is there an exact polynomial-time algorithm for WTF2M?

## Known

Miguel Bosch-Calvo, Fabrizio Grandoni, Yusuke Kobayashi, and Taiki Noguchi ("A PTAS for Weighted Triangle-free 2-Matching", IPCO 2026, pp. 17–31, doi:10.1007/978-3-032-28691-8_2; arXiv:2603.09144v1, p. 3) give a polynomial-time approximation scheme (improving on the folklore $2/3$-approximation) and write verbatim: *"It remains an important open problem in the area to find an exact polynomial-time algorithm for WTF2M, if one exists."*

WTF2M is not known to be $\mathsf{NP}$-hard; exact polynomial-time algorithms are known for special cases including subcubic graphs (Hartvigsen and Li) and graphs with edge-disjoint triangles (Kobayashi). For the *unweighted* triangle-free ($C_{\le 3}$-free) 2-matching problem (TF2M), Hartvigsen gave a polynomial-time algorithm, and Katarzyna Paluch's unpublished preprint (arXiv:2311.13590, v9 May 2025) claims an $O(|V||E|)$-time algorithm for unweighted TF2M (not for WTF2M or square-free 2-matching). This problem is distinct from, and cross-referenced with, the maximum square-free ($C_{\le 4}$-free) 2-matching problem (site entry CS-F-ALG-0081). arXiv and web searches through December 2026 found no exact polynomial-time algorithm for WTF2M.

## Sources

- [A PTAS for Weighted Triangle-free 2-Matching (arXiv:2603.09144)](https://arxiv.org/abs/2603.09144)
- [IPCO 2026 Proceedings (doi:10.1007/978-3-032-28691-8_2)](https://doi.org/10.1007/978-3-032-28691-8_2)
