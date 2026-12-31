# Does Every Achievable (r, c)-Triangle-Regular Graph Have an Abelian Cayley Realization?

## Question

A finite nonempty simple graph $G = (V, E)$ is *$(r, c)$-triangle-regular* (equivalently, $r$-regular with $c$ edges in every open neighborhood) if every vertex $u \in V$ has degree $r$ and its open neighborhood $N(u)$ induces exactly $c$ edges (so every vertex lies in $c$ triangles).

If there exists a finite $(r, c)$-triangle-regular simple graph, must there exist a finite $(r, c)$-triangle-regular **abelian Cayley graph**?

> "Additionally, when the graph is the Cayley graph of an abelian group, we obtain a much more fine-grained characterization of the achievable values of $c$ between $\binom{r}{2} - 5r^{3/2}$ and $\binom{r}{2} - \lfloor\frac{r-2}{2}\rfloor$, which we conjecture to be the correct answer for general graphs as well."
> — Nathan S. Sheffield and Zoe Xi, *Graphs With the Same Edge Count in Each Neighborhood* (`arXiv:2507.14473v1`, Abstract; formalized as Conjecture 1 in Section 1.1: *"If there exists an $(r, c)$-triangle-regular graph, then there exists an $(r, c)$-triangle-regular abelian Cayley graph."*).

The formalization in [TC1173.lean](../../Boundless/Problems/Curated/TC1173.lean) defines $(r, c)$-triangle-regularity [`IsTriangleRegular`](../../Boundless/Problems/Curated/TC1173.lean#L31), abelian Cayley graphs [`IsAbelianCayley`](../../Boundless/Problems/Curated/TC1173.lean#L40), Conjecture 1 [`TriangleRegularAbelianCayleyConjecture`](../../Boundless/Problems/Curated/TC1173.lean#L49), and complete-graph sanity theorems [`sanity_top_isAbelianCayley`](../../Boundless/Problems/Curated/TC1173.lean#L58) and [`sanity_top_isTriangleRegular`](../../Boundless/Problems/Curated/TC1173.lean#L74).

## Known

From the source abstract (arXiv:2507.14473):

> "In a recent paper, Caro, Lauri, Mifsud, Yuster, and Zarb ask which parameters $r$ and $c$ admit the existence of an $r$-regular graph such that the neighborhood of each vertex induces exactly $c$ edges."


- Nair and Vijayakumar (1994, 1996) and Caro, Lauri, Mifsud, Yuster, and Zarb (2024) initiated the study of which pairs $(r, c)$ are achievable by finite $(r, c)$-triangle-regular graphs, showing nonexistence for $\binom{r}{2} - \lfloor r/3 \rfloor \le c \le \binom{r}{2} - 1$ and constructing abelian Cayley realizations (via Cartesian products of cliques) for all $c \le \binom{r}{2} - 5 r^{3/2}$.
- Sheffield and Xi (`arXiv:2507.14473v1`, Jul 2025) tightened the general nonexistence threshold to $\binom{r}{2} - \lfloor (r - 2)/2 \rfloor \le c \le \binom{r}{2} - 1$ and gave a fine-grained characterization of achievable values of $c$ in the intermediate regime $\binom{r}{2} - 5 r^{3/2} \le c \le \binom{r}{2} - \lfloor (r - 2)/2 \rfloor$ for abelian Cayley graphs via an approximate-subgroup lemma in the 99% regime.
- Whether non-abelian or non-Cayley graphs can realize any $(r, c)$ unachievable by abelian Cayley graphs remains open.

## Sources

- Nathan S. Sheffield and Zoe Xi, *Graphs With the Same Edge Count in Each Neighborhood*, `arXiv:2507.14473v1` [math.CO], Jul 2025, https://arxiv.org/abs/2507.14473.
