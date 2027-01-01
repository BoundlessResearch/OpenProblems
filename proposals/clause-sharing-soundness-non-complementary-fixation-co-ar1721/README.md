# Clause-Sharing Soundness, Non-Complementary Fixation Compatibility, and Speedup Lower Bounds in Parallel Resolution Search for 0-1 Multidimensional Knapsack Programs

## Question

Consider a 0-1 integer linear program $\max \{c^\top x : A x \le b,\; x \in \{0, 1\}^n\}$ ($n \ge 1$, $m \ge 1$) partitioned into $P \ge 2$ parallel Resolution Search workers $w_1, \dots, w_P$, where each worker $w_j$ explores a subspace defined by a partial fixation $F_j$ (a consistent set of literals over $\{x_1, \dots, x_n\}$) and an active cardinality hyperplane constraint $\sum_{i=1}^n x_i = k_j$ ($k_j \in \{0, \dots, n\}$). A nogood clause $C$ learned by worker $w_j$ is **valid under $F_j$** if every $x \in \{0, 1\}^n$ satisfying $F_j$ and $c^\top x > z^*$ (current incumbent $z^*$) and $A x \le b$ satisfies $C$.

Two worker fixations $F_i, F_j$ are **non-complementary** if $F_i \cup F_j$ contains no literal and its negation (i.e., $F_i \cup F_j$ is satisfiable). Let $T_{\mathrm{inc}}(P)$ denote the total resolution-tree node count (or wall-clock makespan) when workers share only the scalar incumbent $z^*$, and let $T_{\mathrm{share}}(P, B)$ denote the corresponding quantity when workers may exchange up to $B$ lifted nogood clauses per unit time across non-complementary jobs.

**Open Problem.**
1. **Exact Necessary and Sufficient Pruning Criterion:** Characterize the exact conditions on two non-complementary hyperplane/fixation jobs $(F_i, k_i)$ and $(F_j, k_j)$ under which a lifted clause $C \vee \neg(F_i \setminus F_j)$ learned in job $i$ strictly strengthens the active resolution family of job $j$ (i.e., is not subsumed by existing clauses in $j$ and eliminates at least one feasible partial assignment in $j$).
2. **Parallel Work-Reduction vs. Clause-Database Overhead Bound:** Determine whether there exists an infinite family of 0-1 MKP instances on $n$ variables and $P = \Theta(n)$ workers for which cross-hyperplane clause sharing achieves a super-constant (e.g., $\Omega(P^\delta)$ or exponential) reduction in total resolution work $T_{\mathrm{inc}}(P) / T_{\mathrm{share}}(P, B)$ with polynomial clause-exchange bandwidth $B = \mathrm{poly}(n)$, or prove that under hyperplane partitioning, shared clauses can save at most a constant factor in worst-case resolution proof size.

## Known

Resolution Search (Chvatal, 1997) solves 0-1 integer linear programs (such as the 0-1 Multidimensional Knapsack Problem, MKP) by maintaining a dynamic family of nogood clauses derived from infeasible or sub-incumbent partial assignments and resolving them to certify optimality. Boussier, Vasquez, and SanJuan (2026) close all 23 previously open OR-Library MKP instances with $m = 30$ constraints and $n = 250$ variables using a parallel split-and-keep-half worker architecture across multiple hyperplane subproblems.

Unlike parallel CDCL SAT solvers, where learned conflict clauses are globally valid and freely shared across threads, a clause learned inside one half of a split-and-keep-half job is only valid conditional on that half's partial fixation $F_1$. Lifting the clause by adjoining $\neg F_1$ makes it globally valid but vacuous on the complementary half $F_2$. However, across distinct hyperplane jobs whose fixations are *not* complementary, selective clause sharing could prune overlapping search subspaces -- yet whether and when cross-hyperplane clause sharing yields provable parallel work reduction without exponential communication or subsumption overhead remains open.

- **Complementary-Split Vacuity:** Between sibling halves of a binary variable split ($x_r = 0$ vs. $x_r = 1$), lifted clauses carry the negated split literal and are automatically satisfied in the sibling subspace, yielding zero pruning.
- **Degenerate Guards:** Require $n \ge 2$, $m \ge 1$, $P \ge 2$, and non-empty feasible region so incumbent-based pruning and parallel speedup ratios are strictly well-defined.

Primary source open-problem statement: "We leave this question open, and this is why our workers share only the incumbent."

## Sources

- [Closing the OR-Library instances of the 0-1 Multidimensional Knapsack Problem with 30 constraints and 250 variables by parallel resolution search (arXiv:2612.48590)](https://arxiv.org/abs/2612.48590)
