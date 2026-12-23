# Can a deterministic protocol with a Greater-Than oracle solve binary-encoded $k$-Clique on constant-density random graphs with $O(\log n)$ communication?

## Question

Let $G\sim\mathcal G(n,p,k)$ be the $k$-partite Erdős–Rényi graph: blocks $V_1,\dots,V_k$ of size $n$ (a power of 2), each inter-block pair an edge independently with probability $p$. In $\mathrm{BClique}^{cc}_{block}(G,k)$ Alice and Bob each hold half of the $\log n$ bits of a vertex $v_i\in V_i$ for every block $i$, and must output blocks $i\ne j$ with $\{v_i,v_j\}\notin E(G)$; this is total when $G$ has no transversal $k$-clique. In a deterministic protocol with a Greater-Than oracle each step compares real numbers $a(x)$ and $b(y)$ computed by Alice and Bob from their inputs, at unit cost. Fix a constant $p\in(0,1)$ and $k$ such that $G$ has no $k$-clique asymptotically almost surely. Is there a constant $C$ such that asymptotically almost surely $G$ admits such a protocol solving $\mathrm{BClique}^{cc}_{block}(G,k)$ with cost at most $C\log n$?

## Known

de Rezende, Engström, Ghannane, Janett and Riazanov (Average-Case Hardness of Binary-Encoded Clique in Proof and Communication Complexity, arXiv:2605.10941, ICALP 2026) prove average-case lower bounds for binary-encoded Clique for Cutting Planes, bounded-depth Res($\oplus$) and randomized communication in the dense regime ($p=1-n^{-\delta}$, almost-complete graphs). They note that "for sparse graphs there is always a randomized communication protocol solving k-Clique in binary or unary encoding", while deterministic protocols with a Greater-Than oracle still capture tree-like Cutting Planes and are "significantly weaker than randomized communication", and ask: "Open Problem 1.6. Suppose that Π is a deterministic communication protocol with a Greater Than oracle. Can Π solve k-Clique for Erdős-Rényi graphs of constant sparsity with O(log n) cost?" A negative answer would give tree-like Cutting Planes lower bounds for binary Clique at constant density. For constant $p$, $G$ is a.a.s. clique-free once $k\ge(2+o(1))\log_{1/p}n$, and larger $k$ is no harder (restrict to the first blocks). Related site entry: CS-F-CPLX-0247 (Resolution lower bounds for clique formulas). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Average-Case Hardness of Binary-Encoded Clique in Proof and Communication Complexity](https://arxiv.org/abs/2605.10941)
