# Approximation Complexity of Shared-Memory Parallel DAG Scheduling under Unimodal Non-Monotone Core-Scalability Thresholds

## Question

Let $G = (V, E)$ be an $n$-vertex precedence DAG executing on $P$ shared-memory cores, where each task $v \in V$ is equipped with a unimodal non-monotone runtime function $T_v : \{1, \dots, P\} \to \mathbb{R}_{>0}$ with threshold $p_v^* \in \{1, \dots, P\}$ such that $T_v(p)$ is non-increasing on $\{1, \dots, p_v^*\}$, strictly increasing on $\{p_v^*, \dots, P\}$, and work $W_v(p) = p \cdot T_v(p)$ is non-decreasing on $\{1, \dots, P\}$. A non-preemptive static-allocation schedule assigns each task $v$ a core count $p_v \in \{1, \dots, P\}$ and start time $s_v \ge 0$ respecting precedence ($s_u + T_u(p_u) \le s_v$ for all $(u, v) \in E$) and shared core capacity ($\sum_{v : s_v \le t < s_v + T_v(p_v)} p_v \le P$ for all $t \ge 0$).
1. **Tight Approximation Ratio**: Determine whether minimizing makespan $\max_{v \in V} (s_v + T_v(p_v))$ on general DAGs under unimodal non-monotone profiles with explicit scalability thresholds $p_v^*$ achieves a polynomial-time $(2 - \varepsilon)$-approximation (for some constant $\varepsilon > 0$), or whether it is NP-hard to approximate better than factor $2$ (matching or strictly separating from monotone malleable DAG scheduling).
2. **Dynamic Programming Exactness Threshold**: Characterize the exact treewidth / series-parallel / chain-width structural boundary of $G$ for which Tadonki-style dynamic programming computes an exact optimal core-allocation schedule in polynomial time $O(\mathrm{poly}(n, P))$ versus becoming strongly NP-hard when $P$ is part of the input.

## Known

In classical malleable-task parallel DAG scheduling on $P$ identical processors, each task $v \in V$ of a precedence DAG $G = (V, E)$ has a monotone non-increasing runtime $T_v(p)$ and non-decreasing work $p \cdot T_v(p)$ as core allocation $p \in \{1, \dots, P\}$ grows, enabling constant-factor makespan approximations via LP rounding and shelf/two-phase schedules. In real shared-memory architectures, however, cache coherence, memory-bandwidth saturation, and synchronization overhead induce a per-section scalability threshold $p_v^* \in \{1, \dots, P\}$ beyond which over-provisioning cores strictly degrades section runtime while starving concurrent sections. In `arXiv:2612.35948v1`, Tadonki models a shared-memory program by its workflow graph $G$ together with per-section scalability thresholds and develops a dynamic programming algorithm to compute an efficient static core-allocation schedule, while leaving open the worst-case polynomial-time approximation complexity on general DAGs.

## Sources

- [A Dynamic Programming Approach for Efficient Shared-Memory Parallel Scheduling (arXiv:2612.35948)](https://arxiv.org/abs/2612.35948)
