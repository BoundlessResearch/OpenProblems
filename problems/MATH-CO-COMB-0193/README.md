# Explicit Bijective Proof of the Sibling–Tuft Number Symmetry on Unlabeled Connected Graphs

## Question

Let $\mathcal{C}_n$ denote the set of isomorphism classes of finite, simple, connected undirected graphs on $n$ vertices (unlabeled simple connected graphs of order $n$). For a graph $G = (V(G), E(G))$ and a vertex $v \in V(G)$, let $N(v) = \{u \in V(G) \mid \{u, v\} \in E(G)\}$ be the open neighborhood of $v$ and $\overline{N}(v) = \{v\} \cup N(v)$ be its closed neighborhood. Two vertices $u, v \in V(G)$ are **siblings** if $\overline{N}(u) = \overline{N}(v)$, and a **leaf** (or endpoint) is a vertex of degree $1$.

Define two isomorphism-invariant graph parameters on $\mathcal{C}_n$:
- The **sibling number**
  $$s(G) \coloneqq \max_{v \in V(G)} \bigl|\{u \in V(G) \setminus \{v\} \mid \overline{N}(u) = \overline{N}(v)\}\bigr|,$$
  i.e., the size of the largest set of vertices sharing the same closed neighborhood minus $1$.
- The **tuft number**
  $$t(G) \coloneqq \max_{v \in V(G)} \bigl|\{u \in N(v) \mid \deg_G(u) = 1\}\bigr|,$$
  i.e., the maximal number of leaves attached to a single vertex.

Fürnsinn, Gangl, and Rubey (`arXiv:2505.03665v2`, Oct 2026) proved via the theory of combinatorial species that $s(G)$ and $t(G)$ have a joint symmetric distribution on $\mathcal{C}_n$:
$$\sum_{G \in \mathcal{C}_n} x^{s(G)} y^{t(G)} = \sum_{G \in \mathcal{C}_n} x^{t(G)} y^{s(G)}.$$
More strongly, let the **reduction** of a connected graph $G \neq K_2$ be the leafless, sibling-free (point-distinguishing) graph $R$ obtained by repeatedly removing all leaves and contracting each maximal group of siblings to a single vertex. The joint symmetry holds even when restricted to the subset of $\mathcal{C}_n$ consisting of graphs that reduce to any fixed connected leafless point-distinguishing graph $R$.

**Open Problem:** Construct an **explicit bijection** (and ideally an **involution** $\iota : \mathcal{C}_n \to \mathcal{C}_n$ that is equivariant with respect to graph reduction) on the set of unlabeled simple connected graphs on $n$ vertices that interchanges the sibling number and the tuft number, i.e.,
$$s(\iota(G)) = t(G) \quad \text{and} \quad t(\iota(G)) = s(G) \qquad \text{for all } G \in \mathcal{C}_n.$$

## Known

From the source abstract (arXiv:2505.03665):

> "We exhibit the joint symmetric distribution of the following two parameters on the set of unlabeled, simple, connected graphs with $n$ vertices."


- **Non-triviality on unlabeled connected graphs:** As noted by Fürnsinn, Gangl, and Rubey (2025/2026), no natural bijection on $\mathcal{C}_n$ was previously known (graph complementation fails to preserve connectivity, and Whitney's planar duality is restricted to $3$-connected planar graphs and does not preserve vertex count), and $(s, t)$ is apparently the first known pair of natural non-trivial equidistributed parameters on $\mathcal{C}_n$.
- **Failure on labeled graphs:** The sibling number $s(G)$ and tuft number $t(G)$ are **not** equidistributed on *labeled* connected graphs on $[n]$; the symmetry is genuinely an isomorphism-type (unlabeled) phenomenon, which is why the authors' proof relies on isomorphism-type generating series of combinatorial species. Similarly, replacing closed neighborhoods with open neighborhoods does not yield a joint symmetric distribution with $t(G)$.
- **Relation to Kilibarda (2007) and Gessel–Li (2011):** Earlier work showed that for $n \neq 2$, the number of unlabeled connected point-determining graphs (distinct open neighborhoods), point-distinguishing graphs (distinct closed neighborhoods, i.e., $s(G) = 0$), and leafless graphs (i.e., $t(G) = 0$) on $n$ vertices all coincide. Kilibarda (2007) gave a bijective proof for point-determining vs. leafless graphs, while Gessel and Li (2011) gave a species-theoretic proof. Fürnsinn, Gangl, and Rubey generalize the species decomposition to arbitrary bounds $s(G) \le s$, $t(G) \le t$ via a virtual species whose isomorphism-type series is manifestly symmetric in $s$ and $t$.
- **Refined symmetry and chordal graphs (Theorem 3 & Theorem 30 of `arXiv:2505.03665v2`):** The reduction process is confluent (independent of the order of leaf removals and sibling contractions) and preserves induced $k$-cycles for all $k \ge 4$. Consequently, $(s, t)$ is jointly symmetric on unlabeled connected graphs reducing to any fixed leafless point-distinguishing graph $R$, and in particular on unlabeled connected chordal graphs on $n$ vertices. Moreover, the enumeration for general $R$ reduces to the case where $R$ is a single vertex.
- **Obstructions to naive local tag-swapping (Section 10 of `arXiv:2505.03665v2`):** Representing $G \neq K_2$ by its decorated graph $G_{\operatorname{dec}}$ (tagging vertices adjacent to $k$ leaves by $T_k$ after deleting leaves, and contracting sibling classes of size $k+1$ to vertices tagged $S_k$), simply swapping every tag $S_k \leftrightarrow T_k$ does **not** preserve the validity characterization of decorated graphs (Proposition 32). Furthermore, the number of maximal sibling groups of size $s(G)+1$ and the number of vertices with $t(G)$ leaves are not equidistributed, and explicit small examples show that any reduction-preserving bijection cannot preserve the number of tags.
- **Companion bijective problem (Theorem 4):** Using the same functional equation, Fürnsinn, Gangl, and Rubey also prove that unlabeled connected bi-point-determining graphs (automorphism group containing no transposition) are equinumerous with unlabeled connected leafless point-distinguishing graphs on $n$ vertices, for which no bijective proof is known either.

## Sources

- Florian Fürnsinn, Moritz Gangl, and Martin Rubey, *"Unexpectedly, a Symmetry on Unlabeled Graphs"*, `arXiv:2505.03665v2` [math.CO], October 17, 2026 (v1 May 6, 2025). [https://arxiv.org/abs/2505.03665](https://arxiv.org/abs/2505.03665)
- Ira M. Gessel and Ji Li, *"Enumeration of Point-Determining Graphs"*, Journal of Combinatorial Theory, Series A 118(2):591–612 (2011). [https://doi.org/10.1016/j.jcta.2010.05.004](https://doi.org/10.1016/j.jcta.2010.05.004)
- Goran Kilibarda, *"Enumeration of Unlabelled Mating Graphs"*, Graphs and Combinatorics 23(2):183–199 (2007). [https://doi.org/10.1007/s00373-007-0703-6](https://doi.org/10.1007/s00373-007-0703-6)
