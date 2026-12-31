# Cantor-Bendixson Pattern Rank Upper Bound for Graph Products G x K_n

## Question

Let $G = (V, E)$ be a countable directed graph. A **$k$-pattern** in $G$ ($k \in \mathbb{N}$, Definition 5 of Lehtinen and Lhote, ICALP 2025) is a family $(V_\alpha)_{\alpha < k}$ of pairwise disjoint, non-empty subsets of $V$ such that for all $\alpha \le \beta < k$ and every $v \in V_\beta$, there exists $v' \in V_\alpha$ reachable from $v$ by a non-empty directed path remaining inside $\bigcup_{\gamma < k} V_\gamma$ along non-increasing component indices ($\gamma_1 \ge \gamma_2 \ge \dots \ge \gamma_r$). The **rank** of $G$ (Definition 6) is $k$ if $G$ admits a $k$-pattern and no $(k+1)$-pattern.

Let $K_n$ denote the complete directed graph with self-loops on $n$ vertices, and let $G \times K_n$ be the synchronous product on $V \times \{0, \dots, n-1\}$ with edge $(u, i) \to (v, j)$ iff $(u, v) \in E$.

**Open Problem (`LIPIcs.ICALP.2025.164` / `hal-05144847v1`, Section 4.1):** For every countable directed graph $G$ of finite rank $k \in \mathbb{N}$ and every $n \in \mathbb{N}$, does the synchronous product $G \times K_n$ have rank at most $k n$?

## Known

From the source abstract (DOI:10.4230/LIPIcs.ICALP.2025.164):

> "Over words, nondeterministic Büchi automata and alternating weak automata are as expressive as parity automata with any number of priorities."


- When $G$ has rank $k$ and $n \ge 1$, the synchronous product $G \times K_n$ trivially has rank at least $kn$ (by splitting each pattern component $V_\alpha$ across the $n$ clique copies).
- Lehtinen and Lhote (`LIPIcs.ICALP.2025.164`, Section 4.1, Lemma 17, *Product Lemma*) proved that whenever $t$ is a tree of rank $k \in \mathbb{N}$ and $n \in \mathbb{N}$, the graph $t \times K_n$ has rank at most $kn$ (and hence exact rank $kn$ for $n \ge 1$).
- Extending the upper bound $\operatorname{rank}(G \times K_n) \le kn$ from trees to arbitrary countable directed graphs of finite rank $k$ remains open.

## Sources

- Karoliina Lehtinen and Nathan Lhote, "A Collapse of the Parity Index Hierarchy of Tree Automata, Based on Cantor-Bendixson Ranks", 52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025), [LIPIcs Vol. 334, Article 164](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2025.164) (`hal-05144847v1`), Sections 2 and 4.1.
