# Dimension-Independent Subdeterminant-Only Proximity for Mixed-Integer Linear Programs

## Question

Consider the mixed-integer linear program $(I\text{-MIP})$:
$$\max \{ c^\top x : Ax \le b,\ x_j \in \mathbb{Z} \text{ for all } j \in I \},$$
where $A \in \mathbb{Z}^{m \times n}$ is an integral matrix whose square submatrices all have absolute determinant at most $\Delta$, $b \in \mathbb{Z}^m$ is an integral right-hand side, $c \in \mathbb{R}^n$, and $I \subseteq \{1, \dots, n\}$. Does there exist a function $f(\Delta)$ depending solely on $\Delta$ (independent of the ambient dimension $n$ and of $|I|$) such that for every $I, J \subseteq \{1, \dots, n\}$ for which $(J\text{-MIP})$ admits an optimal solution, and for every optimal solution $w$ of $(I\text{-MIP})$, there exists an optimal solution $z$ of $(J\text{-MIP})$ satisfying $\|w - z\|_\infty \le f(\Delta)$?

## Known

- By Schrijver (§17.2), integrality of the right-hand side $b \in \mathbb{Z}^m$ is essential: if $b$ is allowed to be fractional, $\Omega(n)$ proximity gaps can occur even when $A$ is totally unimodular ($\Delta = 1$).
- Cook, Gerards, Schrijver, and Tardos (1986) established an $O(n\Delta)$ proximity bound between LP and IP optima.
- Paat, Weismantel, and Weltge (`arXiv:1801.08751v1`, *Mathematical Programming*, 2020) proved proximity bounds depending only on $\Delta$ and $|I|$, and verified a dimension-independent bound $f(\Delta)$ when $\Delta \le 2$ and $\{I, J\} = \{\emptyset, \{1, \dots, n\}\}$, leaving the general dimension-independent conjecture (Conjecture 1) open.

In the primary source ([arXiv:1801.08751](https://arxiv.org/abs/1801.08751)), the authors state verbatim: "We conjecture that our bound can be improved to a function that only depends on $ \Delta $, in general."

## Sources

- Joseph Paat, Robert Weismantel, and Stefan Weltge, *Distances of optimal solutions of mixed-integer programs*, [`arXiv:1801.08751v1`](https://arxiv.org/abs/1801.08751), January 2018 (published in *Mathematical Programming*, 2020), Abstract and Conjecture 1.
