# Free Edge-Fault Tolerance for Even-k Graph Emulators

## Question

For an $n$-node positively weighted undirected graph $G = (V, E, w)$, a graph $H = (V, E')$ is an **$f$-edge-fault-tolerant ($f$-EFT) $t$-emulator** of $G$ if for every edge fault set $F \subseteq E$ with $|F| \le f$, when every edge $(u, v) \in E'$ is assigned weight $\operatorname{dist}_{G \setminus F}(u, v)$, the resulting reweighted graph $H^F$ satisfies $\operatorname{dist}_{G \setminus F}(u, v) \le \operatorname{dist}_{H^F}(u, v) \le t \cdot \operatorname{dist}_{G \setminus F}(u, v)$ for all $u, v \in V$.

Open Question 1.8 of Bodwin, Dinitz, and Nazari (`arXiv:2209.03675v2`, Section 1.2):

> **Is there any even constant $k \ge 4$ and constant $c > 0$ such that, for every $n$-node graph and parameter $f = O(n^c)$, there is an $f$-EFT $(2k - 1)$-emulator $H$ satisfying $|E(H)| = O(n^{1 + 1/k})$?**

## Known

- **Odd $k$ (free fault tolerance established)**: Bodwin, Dinitz, and Nazari (`arXiv:2209.03675v2`, Theorems 1 and 2) proved that for $k = 3$ and $f = O(n^{2/9})$, every $n$-node graph admits an $f$-EFT $5$-emulator on $O(n^{4/3})$ edges, and more generally for every fixed odd $k \ge 3$ and $f = O(n^{2/(k(k+1))})$, there exists an $f$-EFT $(2k-1)$-emulator on $O_k(n^{1+1/k})$ edges—matching the Erdős girth-conjecture non-fault-tolerant lower bound $\Omega(n^{1+1/k})$.
- **Even $k = 2$ (negative answer)**: For $k = 2$ (stretch $3$), Bodwin, Dinitz, and Nazari show a lower bound of $\Omega(f^{1/2} n^{3/2})$ edges (matching the $\Theta(f^{1/2})$ fault-tolerance price inherited from EFT spanners), ruling out free fault tolerance at $k = 2$.
- **Parity barrier for even $k \ge 4$**: The SCUM-path double-blocking counting argument in `arXiv:2209.03675v2` relies on the existence of a middle edge in $k$-paths, which holds only when $k$ is odd. Whether any even constant $k \ge 4$ permits free polynomial edge-fault tolerance (checked against subsequent emulator literature including Roditty and Sapir `arXiv:2604.26831v2`) remains open through December 2026.

In the primary source ([arXiv:2209.03675](https://arxiv.org/abs/2209.03675)), the authors state verbatim: "We leave open the precise range of free fault tolerance for odd $k$, and whether a similar phenomenon can be proved for even $k$."

## Sources

- Greg Bodwin, Michael Dinitz, and Yasamin Nazari, *Epic Fail: Emulators can tolerate polynomially many edge faults for free*, ITCS 2023 (LIPIcs 251) / [`arXiv:2209.03675v2`](https://arxiv.org/abs/2209.03675) (November 2022; Section 1.2, Open Question 1.8).
- Liam Roditty and Ariel Sapir, *Weighted Emulators with Local Heaviest Edges Stretch for Undirected Graphs*, [`arXiv:2604.26831v2`](https://arxiv.org/abs/2604.26831) (2026).
