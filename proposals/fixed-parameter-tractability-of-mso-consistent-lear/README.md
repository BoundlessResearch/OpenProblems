# Fixed-Parameter Tractability of MSO-Consistent Learning for Vertex-Subset Classification on Bounded Clique-Width Graphs

## Question

Let $G$ be a $\Lambda$-labeled undirected graph of bounded clique-width $\operatorname{cw}(G) \le c$, and consider hypotheses $h_{\phi, \bar{w}} : 2^{V(G)} \to \{+, -\}$ defined by a monadic second-order ($\mathrm{MSO}$) formula $\phi(X, y_1, \dots, y_\ell) \in \mathrm{MSO}(\Lambda, q, 0, \ell, 1)$ of quantifier rank at most $q$ with one distinguished free set variable $X$ and $\ell$ free parameter vertex variables $\bar{y}$, instantiated with a parameter tuple $\bar{w} \in V(G)^\ell$. Given a training sequence $S = \bigl((U_1, \lambda_1), \dots, (U_m, \lambda_m)\bigr) \in (2^{V(G)} \times \{+, -\})^m$ of labeled vertex subsets, the set-classification learning task asks to return a consistent hypothesis $h_{\phi, \bar{w}}$ (or reject if none exists), parameterized by $c + |\Lambda| + q + \ell$.

**Open Problem (`arXiv:2309.10489v3`, Section 7, pp. 25–26):** Can fixed-parameter tractable ($\mathrm{FPT}$) consistent learning (and agnostic PAC-learning) results on $\Lambda$-labeled graphs of bounded clique-width be lifted from classifying vertex tuples to classifying **subsets of vertices** ($h : 2^{V(G)} \to \{+, -\}$)?

## Known

From the source abstract (arXiv:2309.10489):

> "Within the model-theoretic framework for supervised learning introduced by Grohe and Turán (TOCS 2004), we study the parameterized complexity of learning concepts definable in monadic second-order logic (MSO)."


- Van Bergerem, Grohe, and Runde (`arXiv:2309.10489v3`, CSL 2025) proved that `1D-MSO-Consistent-Learn` (classifying single vertices, $k = 1$) is fixed-parameter linear ($f(c, |\Lambda|, q, \ell) \cdot (|G| + |S|)$) on $\Lambda$-labeled graphs of clique-width at most $c$, relying on encoding the training examples into $G$ via two auxiliary unary vertex labels $P, N$.
- For higher dimensions $k > 1$ (classifying $k$-tuples of vertices), consistent learning becomes $\mathrm{W}[1]$-hard parameterized by $\ell$ even on forests of clique-width $2$, though it remains $\mathrm{FPT}$ parameterized by graph size $|G|$ plus $|\Lambda| + q + k + \ell$, and agnostic PAC-learning `MSO-PAC-Learn` is fixed-parameter linear in $|\Lambda| + q + k + \ell$ on bounded clique-width graphs.
- On arbitrary graph classes without bounded clique-width, even `1D-MSO-Consistent-Learn` is $\text{para-NP}$-hard under FPT Turing reductions (via reduction from $\mathrm{MSO}$ model checking), and the same hardness proof extends immediately to vertex-subset classification—whereas the unary-label encoding trick for $1$-dimensional vertex classification no longer directly applies to training sequences of subsets in $2^{V(G)}$.

## Sources

- Steffen van Bergerem, Martin Grohe, and Nina Runde, "The Parameterized Complexity of Learning Monadic Second-Order Logic", [arXiv:2309.10489v3](https://arxiv.org/abs/2309.10489), Jan 2025 (extended version of CSL 2025), Sections 3, 5, and 7.
