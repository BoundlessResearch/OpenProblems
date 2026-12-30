# Is node-weighted Directed Feedback Vertex Set fixed-parameter tractable on $T_{2k+1}$-free tournaments?

## Question

A tournament is a digraph in which exactly one of the arcs $uv$, $vu$ is present for every pair of distinct vertices. Let $T_{2k+1}$ denote the family of tournaments on $2k+1$ vertices whose minimum directed feedback vertex set has size at least $k$; a tournament is $T_{2k+1}$-free if it contains no sub-tournament belonging to $T_{2k+1}$. In the node-weighted Directed Feedback Vertex Set problem the input is a tournament with nonnegative integer vertex weights and a budget, and the question is whether some vertex set of total weight at most the budget meets every directed cycle (equivalently, every directed triangle). Is this problem fixed-parameter tractable parameterized by $k$ on $T_{2k+1}$-free tournaments, i.e. solvable in time $f(k)\cdot n^{O(1)}$ for some computable function $f$?

## Known

Mahdi Ghorbani and Matthias Mnich, "A Deterministic 9/4-Approximation for Node-Weighted Directed Feedback Vertex Set on Quasi-Transitive Digraphs" (arXiv:2609.16723, September 2026), prove a structural result that yields an algorithm running in time $n^{O(2^k)}$ for every fixed $k$ on $T_{2k+1}$-free tournaments (an XP, not FPT, bound: the exponent grows with $k$). Section 6 states the open question verbatim: "This naturally leads to the question whether the problem is fixed-parameter tractable parameterized by k on T_{2k+1}-free tournaments, and can thus be solved in time f(k) * n^{O(1)} for some computable function f." The companion paper arXiv:2609.15220 gives only a deterministic $(2+\varepsilon)$-approximation for weighted feedback vertex set in tournaments, not an FPT algorithm. Earlier FPT algorithms for Feedback Vertex Set in tournaments (e.g. Kumar and Lokshtanov, $O(1.618^k + n^{O(1)})$) are parameterized by solution size and are unweighted, a different problem. Related but distinct DFVS entries: CS-F-ALG-0086, CS-F-ALG-0097, CS-F-ALG-0106. arXiv and web searches in December 2026 found no FPT resolution.

## Sources

- [A Deterministic 9/4-Approximation for Node-Weighted Directed Feedback Vertex Set on Quasi-Transitive Digraphs](https://arxiv.org/abs/2609.16723)
- [A Deterministic (2+epsilon)-Approximation for Weighted Feedback Vertex Set in Tournaments](https://arxiv.org/abs/2609.15220)
