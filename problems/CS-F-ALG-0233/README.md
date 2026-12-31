# Fixed-Parameter Tractability of Directed Bandwidth on Directed Trees Parameterized by Width

## Question

For a directed acyclic graph $G = (V, A)$ on $n = |V|$ vertices, a *topological ordering* is a bijection $f \colon V \to \{0, 1, \dots, n-1\}$ such that $f(u) < f(v)$ for every arc $(u, v) \in A$. The *directed bandwidth* of $f$ is $\max_{(u, v) \in A} (f(v) - f(u))$, and the **Directed Bandwidth** problem asks, given a DAG $G$ and an integer $b \ge 1$, whether $G$ admits a topological ordering of directed bandwidth at most $b$.

When $G$ is a *directed tree*—either a downward-directed rooted tree (all arcs oriented away from the root) or an upward-directed rooted tree (all arcs oriented toward the root)—its partial-order *width* is the maximum size of an antichain, which equals the number of leaves (and bounds both the number of leaves and the number of branching internal nodes). Is Directed Bandwidth on directed trees fixed-parameter tractable ($\mathsf{FPT}$) parameterized by the partial-order width of the tree?

## Known

From the source abstract (arXiv:2605.03727):

> "In this paper, we study the parameterized complexity of several variants of scheduling with precedence constraints between jobs."


- Bodlaender and Mallem (*The Parameterized Complexity of Scheduling with Precedence Delays: Shuffle Product and Directed Bandwidth*, IWOCA 2026 / `arXiv:2605.03727v1`, May 2026) note that reversing all arcs and reversing the topological ordering $v \mapsto n - 1 - f(v)$ preserves both partial-order width and directed bandwidth, so downward-directed and upward-directed trees are computationally equivalent (`arXiv:2605.03727v1`, Section 2 and Section 4).
- In Section 4 of `arXiv:2605.03727v1`, Bodlaender and Mallem prove that every directed tree satisfies $\mathrm{DBW}(G) \le 2 \cdot \mathrm{width}(G) - 1$, yet Directed Bandwidth on directed trees parameterized by target bandwidth $b$ is $\mathsf{XNLP}$-complete (hence $\mathsf{W}[t]$-hard for all $t$, ruling out $\mathsf{FPT}$ in $b$ under standard assumptions).
- Because $\mathrm{width}(G)$ can be strictly larger than $b$ (for example, $b$ is not bounded below by a function of $\mathrm{width}(G)$), $\mathsf{XNLP}$-completeness in $b$ does not resolve whether the problem is $\mathsf{FPT}$ parameterized by partial-order width. In Section 5 (*Discussion*), Bodlaender and Mallem explicitly highlight settling directed trees parameterized by width as open.
- Related open question from the same source (`arXiv:2605.03727v1`, Section 5): whether single-machine unit-job scheduling $1 \mid \mathrm{prec}(\ell^{\min}), \ell_{i,j} = \ell, p_j = 1 \mid C_{\max} \le D$ is $\mathsf{NP}$-complete for constant minimum delay $\ell \ge 3$.

## Sources

- Hans L. Bodlaender and Maher Mallem (2026), *The Parameterized Complexity of Scheduling with Precedence Delays: Shuffle Product and Directed Bandwidth* (IWOCA 2026 / [arXiv:2605.03727v1](https://arxiv.org/abs/2605.03727)), Sections 2, 4, and 5.
