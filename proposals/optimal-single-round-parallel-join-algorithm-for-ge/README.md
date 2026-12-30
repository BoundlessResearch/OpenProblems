# Optimal Single-Round Parallel Join Algorithm for General Full Conjunctive Queries on Heterogeneous Machines

## Question

Consider evaluating a full conjunctive query $Q$ without self-joins over a matching (skew-free) database $R = (R_1, \dots, R_\ell)$ of relation cardinalities $(m_e)_{e \in E(Q)}$ on domain $[n]$ in a single-round Massively Parallel Computation (MPC) cluster of $p$ heterogeneous machines with capacities $w_1, \dots, w_p > 0$ (where machine $c$ pays normalized cost $N_c / w_c$ when receiving $N_c$ bits). For every query $Q$, does there exist a randomized single-round MPC algorithm matching the Frisk–Koutris per-machine heterogeneous fractional edge-packing lower bound—up to an $O(\log n)$ multiplicative factor with high probability—when each machine $c$ in the lower bound $\sum_{c=1}^p \prod_{e \in E(Q)} (L w_c / m_e)^{u_{c,e}} \ge 1$ may be assigned a different edge packing $u_c$?

## Known

- In *Parallel Query Processing with Heterogeneous Machines* (ICDT 2025 / `arXiv:2501.08896v2`, Sections 4 and 5), Simon Frisk and Paraschos Koutris prove the heterogeneous fractional edge-packing lower bound (`Theorem 12`): for any target load $L$, evaluating $Q$ with bounded failure probability requires $\sum_{c \in [p]} \prod_{e \in E(Q)} (L w_c / m_e)^{u_{c,e}} \ge 1$ whenever $(u_c)_{c \in [p]}$ are fractional edge packings for $Q$ (possibly varying across machines $c$).
- When all relations have equal cardinalities ($m_e = m$), the optimal packings coincide across machines and Frisk–Koutris obtain tight $O(L^* \log n)$ randomized HyperCube-style algorithms (`Theorems 9` and `11`).
- For different relation cardinalities ($m_e$ heterogeneous), Frisk–Koutris solve two restricted families up to $O(\log n)$ (`Theorems 13` and `14`): (i) queries that are both Berge-acyclic and $\alpha$-acyclic (including path queries), and (ii) triangle-type / cycle queries $C_k$. As noted in Section 5 (`main.tex` L735–736), when $Q$ is a general full conjunctive query (for example, queries where different machine capacities activate distinct optimal edge packings $u_c$), designing a matching single-round MPC algorithm remains open.

In the primary source ([arXiv:2501.08896](https://arxiv.org/abs/2501.08896)), the authors state verbatim: "We study the problem of computing a full Conjunctive Query in parallel using $p$ heterogeneous machines."

## Sources

- Simon Frisk and Paraschos Koutris (2025), *Parallel Query Processing with Heterogeneous Machines*, 28th International Conference on Database Theory (ICDT 2025), LIPIcs 328:27 ([arXiv:2501.08896v2](https://arxiv.org/abs/2501.08896)), Sections 4 and 5.
