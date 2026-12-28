# Logarithmic-Step Convergence of Alternating-Direction Label-Propagation Graph Connectivity

## Question

Let $G = (V, E)$ be a simple undirected graph on $n = |V|$ vertices labeled $0, \dots, n-1$ with $m = |E|$ edges. Burkhardt's Algorithm 1 (`arXiv:1808.06705v6`, Section 4) maintains a vertex label array $L_k[v]$ (initialized to $\min(\{v\} \cup N(v))$) and a directed edge multiset $E_k$ (initialized to both $(v, u)$ and $(u, v)$ for every undirected edge $\{u, v\} \in E$). In each synchronous step $k = 1, 2, \dots$:
1. Initialize $L_{k+1} := L_k$.
2. For each $(v, u) \in E_k$:
   - If $u \neq L_k[v]$ (*label propagation*), update $L_{k+1}[u] := \min(L_{k+1}[u], L_k[v])$ and insert $(u, L_k[v])$ into $E_{k+1}$.
   - Otherwise ($u = L_k[v]$, *symmetrization*), insert $(u, v)$ into $E_{k+1}$.

Conjecture 1 (`cnj:convergence`) of Burkhardt (`arXiv:1808.06705v6`, Section 4):
Does Algorithm 1 converge to the minimum vertex label in every connected component in $O(\log n)$ steps for all simple undirected graphs $G$?

## Known

- **Constant edge count and correctness**: Burkhardt (`arXiv:1808.06705v6`, Section 4) proved that $|E_k| = 2m$ in every step (no edge blowup, giving $O(m)$ work per round in PRAM, Stream-Sort, and MapReduce) and that Algorithm 1 always converges to exact connected-component labels.
- **Path graph proof**: For sequentially labeled path graphs, Burkhardt proved (Lemma `lem:fibonacci` and Proposition `prop:fib_convergence`) that label distances satisfy the Fibonacci recurrence, yielding exact convergence in $\log_\phi n = O(\log n)$ steps ($\phi \approx 1.618$).
- **Related concurrent labeling bounds**: Liu and Tarjan (SOSA 2019, `arXiv:1812.06177`) proved $O(\log n)$ round complexity for two related concurrent parent-pointer labeling algorithms (`Algorithm R` / `RA`; algorithms `A` and `S` achieve $O(\log^2 n)$, tight for `S`) while leaving $O(\log n)$ vs. $O(\log^2 n)$ open for other pointer-free variants; Behnezhad et al. (FOCS 2019, `arXiv:1910.05385v2`) gave randomized $O(\log D + \log \log_{m/n} n)$ MPC connectivity.
- **Status through December 2026**: arXiv API searches (`ti:"label propagation" AND all:connectivity` and `au:Burkhardt AND all:"label propagation"`) and Google web searches on Burkhardt's *Parallel Processing Letters* (2021) paper (`arXiv:1808.06705v6`) confirm that general $O(\log n)$ convergence of Algorithm 1 beyond path graphs remains open.

## Sources

- Paul Burkhardt, *Graph Connectivity in Log Steps Using Label Propagation*, *Parallel Processing Letters* 31(4), 2021, 2150021; [`arXiv:1808.06705v6`](https://arxiv.org/abs/1808.06705) (December 2021; Abstract, Section 4 Conjecture 1).
- Sixue Cliff Liu and Robert E. Tarjan, *Simple Concurrent Labeling Algorithms for Connected Components*, SOSA 2019, *OASIcs* 69, 3:1–3:20, [`arXiv:1812.06177`](https://arxiv.org/abs/1812.06177).
