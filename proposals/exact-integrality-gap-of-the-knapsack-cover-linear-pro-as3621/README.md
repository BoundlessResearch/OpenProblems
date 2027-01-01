# Exact Integrality Gap of the Knapsack-Cover Linear Program for Min-Sum Single-Machine Scheduling with General Cost Functions

## Question

Consider the general min-sum single-machine scheduling problem $1 \mid\mid \sum f_j$: given $n$ jobs where each job $j$ has an integral processing time $p_j \in \mathbb{Z}_{>0}$ and an arbitrary nondecreasing, nonnegative completion-time cost function $f_j(C_j)$, find a non-preemptive single-machine schedule minimizing $\sum_{j=1}^n f_j(C_j)$. Cheung, Mestre, Shmoys, and Verschae (arXiv:1612.03339v1) formulate a linear programming relaxation strengthened by knapsack-cover inequalities and give a primal-dual pseudo-polynomial-time algorithm (and a polynomial-time $(4 + \epsilon)$-approximation) whose schedule cost is at most $4$ times the dual objective, proving that factor $4$ is tight for their primal-dual algorithm. Determine whether the integrality gap of the knapsack-cover LP relaxation for $1 \mid\mid \sum f_j$ is strictly less than $4$ (and characterize its exact value), or construct a family of instances whose ratio of optimal integral schedule cost to optimal knapsack-cover LP value approaches $4$.

## Known

The general cost scheduling problem $1 \mid\mid \sum f_j$ unifies weighted completion time, weighted tardiness, and latency-sensitive compute scheduling under arbitrary monotone penalty curves. Cheung, Mestre, Shmoys, and Verschae (arXiv:1612.03339v1) prove their primal-dual analysis is tight at factor $4$ while explicitly leaving open whether the underlying knapsack-cover LP integrality gap itself is strictly below $4$.

As stated in the primary source: "Although we show that this bound is tight for our algorithm, we leave open the question of whether the integrality gap of the LP is less than 4."

## Sources

- [A Primal-Dual Approximation Algorithm for Min-Sum Single-Machine Scheduling Problems (arXiv:1612.03339)](https://arxiv.org/abs/1612.03339)
