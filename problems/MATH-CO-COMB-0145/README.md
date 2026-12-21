# Do all betweenness-uniform graphs with betweenness centrality below $1$ have centrality $\ell/(\ell+1)$?

## Question

For a finite connected simple graph $G$ let $B(u)=\sum_{\{x,y\}\subseteq V(G)}\sigma_{xy}(u)/\sigma_{xy}$ be the (unnormalized) betweenness centrality of a vertex $u$, where $\sigma_{xy}$ is the number of shortest $x$–$y$ paths and $\sigma_{xy}(u)$ the number of them having $u$ as an internal vertex, the sum being over unordered pairs. Call $G$ betweenness uniform (a BUG) if $B(u)=B(v)$ for all $u,v$, so all vertices share a common betweenness value $\alpha$. Is it true that every BUG with $\alpha<1$ has $\alpha=\ell/(\ell+1)$ for some integer $\ell\ge0$?

## Known

Ghanbari, Hartman, Jelínek, Pokorná, Šámal and Valtr (arXiv:2401.00347, "Structure of betweenness uniform graphs with low values of betweenness centrality", December 2023) disprove the earlier Gago–Coroničová-Hurajová–Madaras conjecture that every rational $\alpha\ge3/4$ is the betweenness value of some BUG. Analysing BUGs through their complements, they prove (Theorem 3) that every BUG with betweenness $\alpha\le9/10$ has $\alpha=\ell/(\ell+1)$ for some integer $\ell\ge0$ (in fact $\ell\le9$), and its complement is a disjoint union of stars $K_{1,\ell}$; they also show every low-betweenness BUG has diameter at most $2$. The abstract states "We conjecture that this characterization extends to all the BUGs with betweenness centrality smaller than 1"; a counterexample would have to have betweenness in $(9/10,1)$. Earlier work of the same group (arXiv:2105.06777 on constructions of betweenness-uniform graphs from trees, and arXiv:2109.10594 on the connectivity and diameter of betweenness-uniform graphs, both 2021) studies the class but does not settle the characterization. arXiv searches (ti:"betweenness uniform"; all:"betweenness uniform graphs") and web searches in December 2026 found no claimed resolution; the only later paper on the class is the source itself.

## Sources

- [Structure of betweenness uniform graphs with low values of betweenness centrality](https://arxiv.org/abs/2401.00347)
- [Constructions of betweenness-uniform graphs from trees](https://arxiv.org/abs/2105.06777)
- [On the Connectivity and the Diameter of Betweenness-Uniform Graphs](https://arxiv.org/abs/2109.10594)
