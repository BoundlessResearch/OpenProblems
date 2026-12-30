# Polynomial Kernelization of Token Sliding on Graphs of Girth at Least 5

## Question

In the **Token Sliding** problem, we are given a simple graph $G$ and two independent sets $I_s, I_t \subseteq V(G)$ of size $k \ge 1$. The goal is to decide whether $I_s$ can be transformed into $I_t$ via a sequence of independent sets $I_1 = I_s, I_2, \dots, I_\ell = I_t$ of size $k$ such that for each step, $I_i \triangle I_{i+1} = \{u, v\} \in E(G)$ (sliding one token along an edge).

**Open Problem (`arXiv:2205.01009v1`, Section 1):** Does Token Sliding parameterized by the number of tokens $k$ admit a polynomial kernel on graphs of girth at least $5$?

## Known

- Token Sliding parameterized by $k$ is $\mathsf{W}[1]$-hard on graphs of girth $4$ or less (Bartier et al.).
- Bartier, Bousquet, Hanna, Mouawad, and Siebertz (`arXiv:2205.01009v1`, May 2022) proved that Token Sliding is fixed-parameter tractable ($\mathsf{FPT}$) when parameterized by $k$ on all graphs of girth $5$ or more, completing the girth classification for $\mathsf{FPT}$.
- Whether this $\mathsf{FPT}$ result on girth $\ge 5$ graphs strengthens to a polynomial kernel (as well as tractability when excluding cycles of length $p \pmod q$ or all odd cycles) remains open; subsequent Token Jumping kernelization work (`arXiv:2506.03319`) likewise notes that polynomial kernels for Token Sliding remain wide open.

In the primary source ([arXiv:2205.01009](https://arxiv.org/abs/2205.01009)), the authors state verbatim: "As shown by Bartier et al., the problem is W[1]-hard on graphs of girth four or less, and the authors posed the question of whether there exists a constant $p \geq 5$ such that the problem becomes fixed-parameter tractable on graphs of girth at least $p$."

## Sources

- Valentin Bartier, Nicolas Bousquet, Jihad Hanna, Amer E. Mouawad, and Sebastian Siebertz, "Token sliding on graphs of girth five", [arXiv:2205.01009v1](https://arxiv.org/abs/2205.01009), May 2022.
