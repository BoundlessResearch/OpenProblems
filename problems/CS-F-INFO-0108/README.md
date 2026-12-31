# Strict Zero-Rate Threshold Below 1/2 for Binary Linear Unique-Neighbor Codes

## Question

A binary linear code $\mathcal{C} \subseteq \{0, 1\}^n$ with $m \times n$ parity-check matrix $A \in \mathbb{F}_2^{m \times n}$ has the *unique-neighbor property* with parameter $d$ (equivalently $u(A) \ge d$) if every nonempty subset $S \subseteq \{1, \dots, n\}$ of fewer than $d$ columns contains at least one row $i \in \{1, \dots, m\}$ with weight exactly $1$ when restricted to $S$. Let $R_U(\delta)$ be the maximum asymptotic rate $R = 1 - m/n$ achievable by binary linear codes having the unique-neighbor property at linear distance $d = \delta n$, and let $\delta_U = \inf\{\delta \in [0, 1] : R_U(\delta) = 0\}$ be the corresponding zero-rate threshold.

Is $\delta_U$ strictly less than $1/2$ (in contrast to the classical Plotkin zero-rate threshold $\delta_L = 1/2$ for general binary linear codes)? Equivalently, does there exist $\varepsilon_0 > 0$ such that for every rate $R > 0$ and all sufficiently large $n$, every $\lceil (1 - R)n \rceil \times n$ binary matrix has a nonempty $1$-free set of at most $(1/2 - \varepsilon_0)n$ columns?

> "It is well known that $\delta_L = \frac{1}{2}$ and we conjecture that $\delta_U$ is strictly smaller than $\frac{1}{2}$, i.e., the rate of linear codes with the unique-neighbor property is more strictly bounded. While the conjecture remains open, we prove here several results supporting it."
> — Nati Linial and Edan Orzech, *Bounds on Unique-Neighbor Codes* (`arXiv:2203.10330v3`, Abstract; Conjecture 1.7 & Problem 8.1).

The formalization in [DB969.lean](../../Boundless/Problems/Curated/DB969.lean) defines binary parity-check matrices [`BinMatrix`](../../Boundless/Problems/Curated/DB969.lean#L27), restricted row weights [`rowSubWeight`](../../Boundless/Problems/Curated/DB969.lean#L30), column counts [`colCount`](../../Boundless/Problems/Curated/DB969.lean#L34), the unique-neighbor property [`HasUniqueNeighborProp`](../../Boundless/Problems/Curated/DB969.lean#L39), and the division-free conjecture [`UniqueNeighborThresholdBelowHalf`](../../Boundless/Problems/Curated/DB969.lean#L49), accompanied by the sanity witness [`sanity_identity_2x2_unique_neighbor`](../../Boundless/Problems/Curated/DB969.lean#L59).

## Known

From the source abstract (arXiv:2203.10330):

> "Recall that a binary linear code of length $n$ is a linear subspace $\mathcal{C} = \{x\in\mathbb{F}_2^n\mid Ax=0\}$."


- Every binary linear code with unique-neighbor parameter $d$ has minimum distance at least $d$ (since a nonzero codeword yields a $1$-free column set of even row weights), so $R_U(\delta) \le R_L(\delta)$ and $\delta_U \le \delta_L = 1/2$.
- Linial and Orzech (`arXiv:2203.10330v3`, Apr 2025) prove several supporting upper bounds on $R_U(\delta)$ and analyze the exact gap between the unique-neighbor parameter $u(m, n)$ and minimum-distance parameter $\varepsilon(m, n)$ when $n - m$ is bounded (e.g., $u(4, 8) = 3 < 4 = \varepsilon(4, 8)$), while leaving Conjecture 1.7 ($\delta_U < 1/2$) open.

## Sources

- Nati Linial (Nathan Linial) and Edan Orzech, *Bounds on Unique-Neighbor Codes*, `arXiv:2203.10330v3` [cs.IT], 04 Apr 2025, https://arxiv.org/abs/2203.10330.
