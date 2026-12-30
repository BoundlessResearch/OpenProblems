# $O(n \log^2 n)$-Size Biclique Covers for Capped Graphs

## Question

Does every $n$-vertex capped graph admit a biclique cover of size $O(n \log^2 n)$ (where the size of a biclique cover is the sum of vertex counts $|L| + |R|$ across all bicliques $(L, R)$ in the cover)?

A *capped graph* (also called a terrain-like graph) is a simple graph $G = (V, E)$ equipped with a vertex ordering $1 < 2 < \dots < n$ forbidding the ordered $4$-vertex pattern in which $i < j < k < \ell$, $\{i, k\} \in E$, and $\{j, \ell\} \in E$ while $\{i, \ell\} \notin E$. In Cardinal and Yuditsky (*ESA 2025*, `LIPIcs.ESA.2025.67` / `arXiv:2507.00252v1`, Section 8, *Open questions*), the authors ask:

> "The question of improving the upper bound also remains for capped graphs; do capped graphs admit $O(n\log^2 n)$-size biclique covers?"

Immediate next sentence:

> "For both capped and non-jumping graphs we showed an upper bound of $O(n \log^3 n)$ on the size of their biclique cover."

## Known

- **Upper bound (`LIPIcs.ESA.2025.67` / `arXiv:2507.00252`)**: Cardinal and Yuditsky prove that every $n$-vertex capped graph (and every non-jumping graph) admits a biclique partition — hence a biclique cover — of size $O(n \log^3 n)$, obtained by divide-and-conquer splitting along the vertex order together with an $O(n \log^2 n)$ biclique-cover bound for $2$-dimensional comparability bigraphs.
- **Comparison with related classes (2025–2026)**: Capped graphs generalize the ordered visibility graphs of $x$-monotone terrains (`Ameer et al.`). Subsequent 2026 preprints study chromatic bounds for capped graphs (`arXiv:2610.37578v1`), weighted biclique covers for geometric bipartite graphs (`arXiv:2608.20767v1`), and almost balanced ordered biclique coverings (`arXiv:2606.08506v2`), leaving the $O(n \log^2 n)$ vs. $O(n \log^3 n)$ biclique-cover gap for capped graphs open.

In the primary source ([arXiv:2507.00252](https://arxiv.org/abs/2507.00252)), the authors state verbatim: "It also directly implies the bounds for Zarankiewicz's problem derived by Basit, Chernikov, Starchenko, Tao, and Tran (\textit{Forum Math."

## Sources

- Jean Cardinal and Yelena Yuditsky, *"Compact Representation of Semilinear and Terrain-Like Graphs"*, 33rd Annual European Symposium on Algorithms (ESA 2025), LIPIcs Vol. 351, Article 67, pp. 67:1–67:17. [DOI:10.4230/LIPIcs.ESA.2025.67](https://doi.org/10.4230/LIPIcs.ESA.2025.67)
- Full version: [arXiv:2507.00252v1](https://arxiv.org/abs/2507.00252) (Section 8, Open questions)
