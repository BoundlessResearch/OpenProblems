# Are there graphs without a perfect matching whose perfect matching formula needs exponential-size Polynomial Calculus refutations over $\mathbb F_2$?

## Question

For a graph $G$ let $\mathrm{PM}(G)$ be the polynomial system over $\mathbb F_2$ with variables $x_e,\bar x_e$ for the edges $e$, the axioms $x_e^2-x_e$, $\bar x_e^2-\bar x_e$, $1-x_e-\bar x_e$, and, for every vertex $v$, $\sum_{e\ni v}x_e-1$ and $x_e x_{e'}$ for distinct edges $e,e'$ at $v$. Is there $\varepsilon>0$ and an infinite family of graphs $G$ on an even number $n$ of vertices, with no perfect matching, such that every Polynomial Calculus refutation of $\mathrm{PM}(G)$ over $\mathbb F_2$ has size (total number of monomials) at least $2^{n^\varepsilon}$?

## Known

Open question in Section 6.3 of Austrin and Risse (TheoretiCS 1:2, 2022; arXiv:2201.10835v3): "Are there graphs that do not admit perfect matchings but PC_F2 requires exponential size refutations?" They prove that on sparse random $d$-regular graphs with an odd number of vertices the perfect matching formula needs degree $\Omega(n/\log n)$ (hence large size) in Polynomial Calculus over fields of characteristic $\neq2$ and in Sum-of-Squares, and exponential size in bounded-depth Frege, by reduction from Tseitin formulas; over characteristic $2$ the odd case is easy by parity (Gaussian elimination). Biswas and Nenadov (arXiv:2506.07700v2, February 2026) extend the degree lower bound to all $d$-regular spectral expanders on an odd number of vertices, again outside characteristic $2$. Unbalanced complete bipartite graphs (the onto functional pigeonhole principle) are not candidates: that formula is easy for Polynomial Calculus over every field, as the source recalls. The Drive check's arXiv searches (title and abstract, including "perfect matching" with "polynomial calculus" and characteristic) and a web search in December 2026 found no resolution.

## Sources

- [Perfect Matching in Random Graphs is as Hard as Tseitin](https://arxiv.org/abs/2201.10835)
- [Refuting Perfect Matchings in Spectral Expanders is Hard](https://arxiv.org/abs/2506.07700)
