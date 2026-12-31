# Can the Excess m̃_2(r) - 2^(r-1) for Non-2-DP-Colorable r-Uniform Hypergraphs Be Arbitrarily Large?

## Question

Let $\widetilde{m}_2(r)$ denote the minimum number of edges in a finite $r$-uniform hypergraph $\mathcal{H}$ (a set of distinct $r$-element subsets of a vertex set $X$) that is not $2$-DP-colorable — equivalently, for which there exists a maximal $2$-fold cover assigning to each edge $e \in \mathcal{H}$ a complementary pair $\{\varphi_e, \overline{\varphi}_e\}$ of forbidden $2$-colorings $e \to \{0,1\}$ such that no $c : X \to \{0,1\}$ avoids all forbidden patterns.

The union bound gives $\widetilde{m}_2(r) \ge 2^{r-1}$ for every $r \ge 1$. Is it true that $\widetilde{m}_2(r) - 2^{r-1}$ is unbounded, i.e.,
$$\limsup_{r \to \infty} \left(\widetilde{m}_2(r) - 2^{r-1}\right) = \infty?$$

> "On the other hand, when $r \ge 2$ is even, we prove that the lower bound $\widetilde{m}_2(r) \ge 2^{r-1}$ is not sharp, i.e., $\widetilde{m}_2(r) \ge 2^{r-1} + 1$. Whether this result holds for any odd values of $r$ remains an open problem. Nevertheless, we conjecture that the difference $\widetilde{m}_2(r) - 2^{r-1}$ can be arbitrarily large."
> "Problem 1.11. ... Do there exist any $r \in \mathbb{N}^+$ such that $\widetilde{m}_2(r) \ge 2^{r-1} + 2$? Is it true that, in fact, $\limsup_{r \to \infty} (\widetilde{m}_2(r) - 2^{r-1}) = \infty$?"
> — Anton Bernshteyn and Alexandr Kostochka, *DP-Colorings of Hypergraphs* (`arXiv:1807.08178v4` / *Eur. J. Combin.* 78, 2019, Abstract & Problem 1.11).

The formalization in [FM588.lean](../../Boundless/Problems/Curated/FM588.lean) defines finite $r$-uniform hypergraphs [`IsUniformHypergraph`](../../Boundless/Problems/Curated/FM588.lean#L29), proper $2$-DP-colorings under maximal $2$-fold covers [`IsProperTwoDPColoring`](../../Boundless/Problems/Curated/FM588.lean#L38), $2$-DP-colorability [`IsTwoDPColorable`](../../Boundless/Problems/Curated/FM588.lean#L46), the $\limsup$ conjecture [`UnboundedTwoDPExcess`](../../Boundless/Problems/Curated/FM588.lean#L54), and sanity checks [`sanity_empty_colorable`](../../Boundless/Problems/Curated/FM588.lean#L62) and [`sanity_K3_not_twoDPColorable`](../../Boundless/Problems/Curated/FM588.lean#L71).

## Known

From the source abstract (arXiv:1807.08178):

> "Classical problems in hypergraph coloring theory are to estimate the minimum number of edges, $m_2(r)$ (respectively, $m^\ast_2(r)$), in a non-$2$-colorable $r$-uniform (respectively, $r$-uniform and simple) hypergraph."


- Unlike ordinary $2$-coloring of $r$-uniform hypergraphs (where $m_2(r) = \Omega(\sqrt{r/\log r}\, 2^r)$ by Radhakrishnan–Srinivasan), Bernshteyn and Kostochka (`arXiv:1807.08178`, 2019) proved that the trivial lower bound $2^{r-1}$ is asymptotically sharp: $\widetilde{m}_2(r) \le (1 + o(1)) 2^{r-1}$ (more precisely, $\widetilde{m}_2(r) \le 2^{r-1} + 2^{\lfloor r/2 \rfloor}$).
- For every even $r \ge 2$, Bernshteyn and Kostochka proved $\widetilde{m}_2(r) \ge 2^{r-1} + 1$, with $\widetilde{m}_2(2) = 3$ and $9 \le \widetilde{m}_2(4) \le 10$.
- Vladimir N. Potapov (*Electron. J. Combin.* 29(3), 2022, #P3.37, `arXiv:1905.04461v5`) resolved the first part of Problem 1.11 for all odd $r$: via splittings of the Boolean hypercube into pairs of antipodal faces, $\widetilde{m}_2(r) = 2^{r-1}$ holds for every odd $r \ge 3$.
- Consequently, the remaining questions in Problem 1.11 — whether $\widetilde{m}_2(r) \ge 2^{r-1} + 2$ for some even $r$, and whether $\limsup_{r \to \infty} (\widetilde{m}_2(r) - 2^{r-1}) = \infty$ (along even $r$) — remain open.

## Sources

- Anton Bernshteyn and Alexandr Kostochka, *DP-Colorings of Hypergraphs*, `arXiv:1807.08178v4` [math.CO], Jul 2020 (*European Journal of Combinatorics* 78, 2019, pp. 134–146), https://arxiv.org/abs/1807.08178.
- Vladimir N. Potapov, *DP-Colorings of Uniform Hypergraphs and Splittings of Boolean Hypercube into Faces*, `arXiv:1905.04461v5` [math.CO], Apr 2022 (*Electronic Journal of Combinatorics* 29(3), 2022, #P3.37), https://arxiv.org/abs/1905.04461.
