# Polynomial-Time Solvability of Directed Bandwidth on Downward and Upward Directed Caterpillars

## Question

For a directed acyclic graph $G = (V, A)$ on $n = |V|$ vertices, a *topological ordering* is a bijection $f \colon V \to \{0, 1, \dots, n - 1\}$ satisfying $f(u) < f(v)$ for every arc $(u, v) \in A$. Its *directed bandwidth* is $\max_{(u, v) \in A} (f(v) - f(u))$, and **Directed Bandwidth** asks, given $G$ and $k \ge 1$, whether $G$ admits a topological ordering of directed bandwidth at most $k$.

A *downward* (out-tree) or *upward* (in-tree) *directed caterpillar* is a rooted downward- or upward-directed tree in which all vertices of underlying undirected degree strictly greater than $2$ lie on a single simple path.

**Conjecture (`arXiv:2605.03727v1`, Section 5):** Directed Bandwidth restricted to downward or upward directed caterpillars is polynomial-time solvable.

## Known

From the source abstract (arXiv:2605.03727):

> "In this paper, we study the parameterized complexity of several variants of scheduling with precedence constraints between jobs."


- Bodlaender and Mallem (*The Parameterized Complexity of Scheduling with Precedence Delays: Shuffle Product and Directed Bandwidth*, IWOCA 2026 / `arXiv:2605.03727v1`, May 2026, Section 2 and Section 4) prove that Directed Bandwidth on general downward or upward directed trees is $\mathsf{XNLP}$-complete parameterized by the target bandwidth $k$.
- In the undirected setting, Bodlaender (*Parameterized complexity of Bandwidth of Caterpillars and Weighted Path Emulation*, `arXiv:2012.01226v1`, 2020) and Bodlaender, Groenland, Jacob, Jaffke, and Lima (2021–2022) proved that undirected **Bandwidth** is already $\mathsf{W}[t]$-hard for all $t$ (and $\mathsf{XNLP}$-complete) even on caterpillars with hair length at most $3$.
- In Section 5 (*Discussion*) of `arXiv:2605.03727v1`, Bodlaender and Mallem explain why the undirected hardness constructions do not directly carry over to uniformly oriented (downward or upward) directed caterpillars and conjecture that Directed Bandwidth is solvable in polynomial time on this class.
- Related open problem from the same paper (`arXiv:2605.03727v1`, Section 5): `B249ccf-TC1253` (`a related open problem`) asks whether Directed Bandwidth on general directed trees is fixed-parameter tractable ($\mathsf{FPT}$) parameterized by partial-order width.

## Sources

- Hans L. Bodlaender and Maher Mallem (2026), *The Parameterized Complexity of Scheduling with Precedence Delays: Shuffle Product and Directed Bandwidth* (IWOCA 2026 / [arXiv:2605.03727v1](https://arxiv.org/abs/2605.03727)), Sections 2, 4, and 5.
- Hans L. Bodlaender (2020), *Parameterized complexity of Bandwidth of Caterpillars and Weighted Path Emulation* ([arXiv:2012.01226v1](https://arxiv.org/abs/2012.01226)).
