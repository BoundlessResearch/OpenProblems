# Is there a polynomial-time approximation with ratio below 2 for the minimum-cost $k$-arc-connected spanning subgraph problem?

## Question

In the minimum-cost $k$-arc-connected spanning subgraph problem (min-cost $k$-ACSS) the input is a digraph $G$ that is $k$-arc-connected (every nonempty proper vertex set has at least $k$ leaving arcs) with nonnegative arc costs, and the task is a $k$-arc-connected spanning subgraph of minimum cost. Is there a constant $\rho<2$ and a polynomial-time algorithm that, for every $k\ge1$, outputs a solution of cost at most $\rho$ times the optimum?

## Known

Laekhanukit, Oveis Gharan and Singh (A Rounding by Sampling Approach to the Minimum Size k-Arc Connected Subgraph Problem, ICALP 2012, arXiv:1205.1262) write: "The min-cost k-ACSS problem has a 2-approximation algorithm [FJ81], and it has been a long standing open problem to improve this bound", and conclude: "The main open problem is to find a better than factor 2-approximation algorithm for the minimum cost strongly connected subgraph problem." The factor 2 is due to Frederickson and JáJá (1981). For the unweighted (minimum-size) versions much better ratios are known; related but not a resolution: Hajiaghayi and Yun (Breaking the 3/2 Barrier for Minimum Strongly Connected Spanning Subgraphs, arXiv:2611.35563, November 2026) give a $(3/2-\varepsilon_0)$-approximation, $\varepsilon_0>2^{-331}$, for the UNWEIGHTED minimum strongly connected spanning subgraph problem only. Distinct entries: the undirected weighted 2-edge-connected spanning subgraph problem (CS-F-OPT-0053) and the unweighted 2-ECSS (CS-F-OPT-0005). arXiv searches (abstracts with "strongly connected" and "spanning subgraph" and approximation; with k-arc-connected) and a web search in December 2026 found no better-than-2 algorithm for the weighted case.

## Sources

- [A Rounding by Sampling Approach to the Minimum Size k-Arc Connected Subgraph Problem](https://arxiv.org/abs/1205.1262)
- [Breaking the 3/2 Barrier for Minimum Strongly Connected Spanning Subgraphs](https://arxiv.org/abs/2611.35563)
