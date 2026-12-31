# Is Line Sum Optimization for (0,1)-Matrices with Arbitrary Row and Column Functions Solvable in Polynomial Time?

## Question

Given positive integers $m, n$, a prescribed integer $e \le mn$, and arbitrary integer-valued functions $g_i : \{0, 1, \dots, n\} \to \mathbb{Z}$ ($i \in \{1, \dots, m\}$) and $f_j : \{0, 1, \dots, m\} \to \mathbb{Z}$ ($j \in \{1, \dots, n\}$) given explicitly as tables of binary-encoded integers, the *line sum optimization problem* asks to find a $(0, 1)$-matrix $A \in \{0, 1\}^{m \times n}$ with exactly $e$ ones ($\sum_{i,j} A_{i,j} = e$) minimizing
$$\sum_{i=1}^m g_i(r_i(A)) + \sum_{j=1}^n f_j(c_j(A)),$$
where $r_i(A) = \sum_{j=1}^n A_{i,j}$ and $c_j(A) = \sum_{i=1}^m A_{i,j}$ are the row and column sums of $A$. (Equivalently, degree-sequence optimization over the complete bipartite graph $K_{m,n}$ with arbitrary vertex cost functions.)

Can the line sum optimization problem (equivalently, its threshold decision version with binary-encoded costs) be solved in deterministic polynomial time?

> "We conjecture that the more general line sum optimization problem, of finding a matrix minimizing the sum of given functions evaluated at its row sums and column sums, can also be solved in polynomial time."
> "We conjecture that the line sum problem, which is the degree sequence problem over $H = K_{m,n}$, as well as the degree sequence problem over $H = K_n$, are polynomial time solvable for arbitrary functions at the vertices, not necessarily identical."
> — Shmuel Onn, *On Line Sum Optimization* (`arXiv:2012.02617v1` / *Linear Algebra and its Applications* 610, 2021, Abstract and Section 1).

The formalization in [TC1172.lean](../../Boundless/Problems/Curated/TC1172.lean) defines a standalone deterministic one-tape Turing machine [`TM`](../../Boundless/Problems/Curated/TC1172.lean#L81) and polynomial-time class [`InP`](../../Boundless/Problems/Curated/TC1172.lean#L110), logarithmic binary integer encoding [`encodeIntBin`](../../Boundless/Problems/Curated/TC1172.lean#L131), line-sum instances [`LineSumInst`](../../Boundless/Problems/Curated/TC1172.lean#L146) (including the prescribed nonzero count $e \le mn$), feasibility [`HasFeasibleLineSumMatrix`](../../Boundless/Problems/Curated/TC1172.lean#L180), canonical binary instance encoding [`encodeLineSumInst`](../../Boundless/Problems/Curated/TC1172.lean#L185), the conjecture [`LineSumOptimizationInP`](../../Boundless/Problems/Curated/TC1172.lean#L205), and the $1 \times 1$ threshold sanity check [`sanity_1x1_threshold`](../../Boundless/Problems/Curated/TC1172.lean#L210).

## Known

From the source abstract (arXiv:2012.02617):

> "We conjecture that the more general {\em line sum optimization problem}, of finding a matrix minimizing the sum of given functions evaluated at its row sums and column sums, can also be solved in polynomial time."


- Over general graphs $H$, degree-sequence optimization is NP-hard even for $f_v(x) = -x^2$ at all vertices (and NP-hard on general bipartite graphs when functions are convex on one side and concave on the other), but is polynomial-time solvable when all functions are convex (Deza–Levin–Meesum–Onn) or when $H$ has bounded treewidth (Onn, *Optim. Lett.* 2023).
- Over $H = K_{m,n}$, Shmuel Onn (`arXiv:2012.02617v1`, *LAA* 610, 2021) proved polynomial-time solvability for *column sum optimization* (prescribed row sums) when either all column functions $f_j$ are identical or all row sums are bounded by a constant.
- Koutecký and Onn (`arXiv:2011.09932v2`, *Discrete Appl. Math.* 298, 2021) proved polynomial-time solvability for the *uniform* line sum problem (all $g_i$ identical and all $f_j$ identical) and the *monotone* problem (non-increasing row and column sums).
- The general case over $K_{m,n}$ with arbitrary distinct row and column functions (and even column sum optimization with arbitrary row sums and distinct $f_j$) remains open.

## Sources

- Shmuel Onn, *On Line Sum Optimization*, `arXiv:2012.02617v1` [math.OC], Dec 2020 (*Linear Algebra and its Applications* 610, 2021), https://arxiv.org/abs/2012.02617.
- Martin Koutecký and Shmuel Onn, *Uniform and Monotone Line Sum Optimization*, `arXiv:2011.09932v2` [math.OC], Feb 2021 (*Discrete Applied Mathematics* 298, 2021, pp. 165–170), https://arxiv.org/abs/2011.09932.
