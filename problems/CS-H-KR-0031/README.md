# Optimal Worst-Case Goal Latency Exponent in Online Lifelong Multi-Agent Path Finding at the Reachability Threshold

## Question

**Original Open Question (Path B)**:
Known results bound the optimal worst-case online latency exponent only within $[2, 5]$: Theorem 2 of `arXiv:2612.44327v1` gives $\alpha^{*} \le 5$ (via $O(n^{3}|V|^{2})$), whereas even on trees or single-corridor bridged graphs at $E = L(G)$ where $n = \Theta(N)$ agents sequentially require traversal of a single $\Theta(N)$-length bridge bottleneck, $\Lambda_{\mathrm{online}}(G, n) = \Omega(N^{2})$ (and classic one-shot pebble-motion reconfiguration diameter on general graphs is $\Theta(N^{3})$).
1. Determine the exact worst-case polynomial exponent $\alpha^{*} \in [2, 5]$ of $\Lambda_{\mathrm{online}}(G, n)$ over all connected graphs $G$ with $E = |V| - n \ge L(G)$ (including whether parallel multi-agent rearrangement or amortized priority scheduling achieves $\Lambda_{\mathrm{online}}(G, n) = O(|V|^{3})$ or $\tilde{O}(n|V|^{2})$, or whether an adversarial goal stream on trees or bridged graphs forces $\Lambda_{\mathrm{online}}(G, n) = \Omega(|V|^{3+\delta})$ for some $\delta > 0$).
2. Determine whether relaxing the empty-vertex budget by an additive constant $E \ge L(G) + c$ (or a constant fraction $E \ge \varepsilon |V|$) strictly lowers the optimal worst-case online latency exponent $\alpha^{*}$ compared to the sharp threshold $E = L(G)$.

## Known

**Primary Source Anchor**: Manit Agarwal, *Lifelong Reachability in Multi-Agent Path Finding for All Maps through Empty Vertex Routing*, `arXiv:2612.44327v1 [cs.MA]`, December 28, 2026 (`https://arxiv.org/html/2612.44327v1`).

**Technical Context and Formal Statement**:
Let $G = (V, E_{G})$ be a connected undirected graph on $N = |V|$ vertices occupied by $n \le N$ agents $\{a_{1}, \dots, a_{n}\}$ at distinct vertices $\pi_{i}[t] \in V$, leaving $E = N - n$ empty vertices. In synchronous lifelong Multi-Agent Path Finding (MAPF), at each discrete step $t \ge 0$, every agent moves to an adjacent vertex or waits ($\pi_{i}[t+1] \in N_{G}(\pi_{i}[t]) \cup \{\pi_{i}[t]\}$) subject to no vertex collisions ($\pi_{i}[t] \ne \pi_{j}[t]$ for $i \ne j$) and no edge swaps ($\neg(\pi_{i}[t] = \pi_{j}[t+1] \land \pi_{i}[t+1] = \pi_{j}[t])$), while synchronous chain moves and cycle rotations are permitted. Whenever agent $a_{i}$ reaches its active goal $g_{i} \in V$, it immediately receives a new goal $g_{i}' \in V$ chosen by an adaptive adversary.

Let $\mathcal{S}(G)$ be the set of maximal bridge paths (passages) $s = (v_{0}, \dots, v_{m})$ whose internal vertices have degree $2$, with $|s| = m$ edges and $j(s) \in \{0, 1, 2\}$ counting the endpoints of $s$ that are junctions ($\deg \ge 3$) not lying on any cycle of $G$. Define $\ell(s) = |s| + j(s)$ and the graph reachability invariant
$$L(G) = \max\bigl(\{0\} \cup \{\ell(s) : s \in \mathcal{S}(G)\}\bigr).$$
In `arXiv:2612.44327v1`, Agarwal proves (**Theorem 1** and **Theorem 2**) that $G$ has lifelong reachability if and only if $E \ge L(G)$. On the constructive side, the online one-step planner EVR-PIBT routes the single highest-priority agent through blocked passages using guarded empty-vertex rearrangement rounds: each round takes $O(n|V|)$ steps (**Lemma 4**), each top-agent turn finishes in $O(n^{2}|V|^{2})$ steps (**Lemma 5**), and every agent reaches every assigned goal within
$$T_{\mathrm{EVR\text{-}PIBT}}(G, n) = O(n^{3}|V|^{2}) = O(|V|^{5})$$
steps (**Theorem 2**).

For any connected graph $G = (V, E_{G})$ and agent count $n \le |V| - L(G)$, define the **minimax online adversarial goal latency** $\Lambda_{\mathrm{online}}(G, n)$ as the smallest integer $T \ge 0$ for which there exists a deterministic online lifelong MAPF policy $\Pi$ (whose move at step $t$ depends only on $G$, the history up to step $t$, and the current active goals $(g_{1}[t], \dots, g_{n}[t])$, with no access to future goals) such that from every valid start configuration $S$ and against every adaptive goal adversary, every assigned goal is reached within at most $T$ steps of assignment. Define the worst-case polynomial latency exponent at the exact reachability threshold by
$$\alpha^{*} = \inf\left\{\alpha > 0 : \sup_{|V| = N,\; 1 \le n \le N - L(G)} \Lambda_{\mathrm{online}}(G, n) = O(N^{\alpha})\right\}.$$

## Sources

- [Lifelong Reachability in Multi-Agent Path Finding for All Maps through Empty Vertex Routing (arXiv:2612.44327)](https://arxiv.org/abs/2612.44327)
