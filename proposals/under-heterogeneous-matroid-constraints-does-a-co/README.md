# Under heterogeneous matroid constraints, does a complete EF1 allocation always exist when a complete feasible allocation exists?

## Question

Let $n\ge2$ agents share $m\ge1$ indivisible goods. Each agent $i$ has her own matroid $\mathcal M_i$ on the set of goods (heterogeneous feasibility constraints) and her own additive nonnegative valuation $v_i$. A complete allocation assigns every good to exactly one agent; it is feasible if each agent's bundle is independent in her own matroid $\mathcal M_i$, and EF1 if for every ordered pair $(i,j)$ either agent $j$'s bundle $A_j$ is empty or there is a good $g\in A_j$ with $v_i(A_j\setminus\{g\})\le v_i(A_i)$. If some complete feasible allocation exists, must a complete feasible EF1 allocation exist?

## Known

Stated as an open problem in "On Fair Division under Heterogeneous Matroid Constraints" (Dror, Feldman, Segal-Halevi; arXiv:2010.07280, October 2020; AAAI 2021; JAIR 76, 2023): "An open problem is the existence of EF1 complete allocations among heterogeneous agents." The paper gives partial positive results (e.g. $n\le2$; identical base-orderable matroids for at most three agents; heterogeneous partition matroids with binary valuations) and impossibilities (e.g. even two agents with identical matching constraints may admit no feasible EF1 allocation; EFX can fail). arXiv and web searches in December 2026 found no general resolution. This is the HETEROGENEOUS (per-agent) generalization of the shared single-matroid question CS-J-FAIR-0053 (arXiv:2608.31121): a positive answer here implies the shared case, but not conversely, so the source singles out the heterogeneous case as its own open problem.

## Sources

- [On Fair Division under Heterogeneous Matroid Constraints](https://arxiv.org/abs/2010.07280)
