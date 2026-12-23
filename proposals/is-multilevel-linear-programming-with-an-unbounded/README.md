# Is multilevel linear programming with an unbounded number of levels in PSPACE?

## Question

In a $k$-level (optimistic) linear program, players $1,\dots,k$ choose $x_1,\dots,x_k$ in turn. Player $l$ minimises $\sum_{i\ge l}c_{li}^\top x_i$ subject to $\sum_i A_{li}x_i\ge b_l$ and to $(x_{l+1},\dots,x_k)$ being an optimal solution of player $l+1$'s problem given $x_1,\dots,x_l$. The feasible set is that of player 1. $k$-VAL asks, given rational data $(A,b,c)$ and $t$, whether some feasible solution has player-1 objective at most $t$. Is $k$-VAL in PSPACE when $k$ is part of the input?

## Known

Jeroslow (1985) showed $\Sigma^p_{k-1}$-hardness of $k$-level linear programming, so the problem is PSPACE-hard when $k$ is part of the input. Sugishita and Carvalho (Decision Problems in Multilevel Linear Programming, arXiv:2605.04929, 2026) prove $\Sigma^p_{k-1}$-completeness of $k$-VAL and of unboundedness for every fixed $k$, and treat mixed-binary extensions. Section 5: \"For multilevel (continuous) LP, however, it remains open whether the decision problem with unbounded k lies in PSPACE (PSPACE-hardness is immediate).\" General linear real arithmetic with unboundedly many quantifier alternations is not known to be in PSPACE, so this does not follow from known results. Version imported: the formal $k$-VAL of §2 (a feasible solution of value at most $t$). The abstract speaks of the optimal value being at most $t$, which can differ for $k\ge3$ because the infimum may not be attained. Searches of arXiv (multilevel linear programming in the title; multilevel linear with PSPACE; author Sugishita) and a web search in December 2026 found no answer; the later papers 2605.25100 and 2607.15369 treat fixed $k$ and bilevel integer programs.

## Sources

- [Decision Problems in Multilevel Linear Programming](https://arxiv.org/abs/2605.04929)
