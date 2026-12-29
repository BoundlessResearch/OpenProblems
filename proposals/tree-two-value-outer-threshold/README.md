# What determines the connected EF1outer threshold of a tree with two common vertex values?

## Question

Let $T$ be a finite nonempty tree. All agents share an additive valuation with vertex weights in $\{a,b\}$ for arbitrary $0\le a\le b$. Allocate all vertices in disjoint bundles, each connected or empty. For each ordered pair of agents $i,j$, require either $v(A_i)\ge v(A_j)$ or a vertex $x\in A_j$ such that $A_j\setminus\{x\}$ is connected or empty and $v(A_i)\ge v(A_j\setminus\{x\})$.

Give a structural characterization in terms of $T$ of the least positive integer $k$ such that for every $k'\ge k$, every choice of the two weights and every placement of them admits such an allocation to $k'$ agents.

## Known

Theorem 7 characterizes the common binary case via bad sets. Its threshold is a lower bound here since zero and one are allowed. The vertex count is an upper bound by singleton bundles.

Positive low weights can accumulate along connecting paths. A structural obstruction criterion would explain whether these paths change the threshold obtained with zero and one.

## Sources

- [Fair Division of Graphs: Beyond Traceability](https://arxiv.org/abs/2608.29902), arXiv:2608.29902 (2026), Theorem 7 and Section 7.
