# Reverse-Reply Winning Strategy for the Permutation Avoidance Game PAP

## Question

Fix a pattern length $k \ge 1$ and permutation length $n \ge 1$. In the normal-play impartial game **PAP** (*Permutations Avoiding Patterns*, `arXiv:2603.16004v1`, Definition 1.1), starting from $F_0 = \emptyset \subseteq S_k$ (active set $\operatorname{Av}_n(\emptyset) = S_n$), two players alternate choosing a pattern $p \in S_k$ that is *legal* from the current forbidden set $F$ (meaning at least one $\pi \in \operatorname{Av}_n(F)$ contains $p$), updating $F \leftarrow F \cup \{p\}$. The first player with no legal move loses.

Does **Conjecture 2.9** (`arXiv:2603.16004v1`, Section 2) hold: for every pattern length $k \ge 3$, does there exist a threshold $n_0(k)$ such that Player II's move-by-move **reverse strategy** (replying to each Player I move $p$ with its reverse permutation $p^r \in S_k$) is a winning strategy on $S_n$ for all $n \ge n_0(k)$ (in particular, $\operatorname{sg}(S_n, k) = 0$)?

## Known

- **Small $k$ & finite obstructions (`arXiv:2603.16004v1`, Henning Ulfarsson, March 2026):** For $k = 1$, $\operatorname{sg}(S_n, 1) = 1$; for $k = 2$, $p \mapsto p^r$ pairs $12$ and $21$ immediately ($\operatorname{sg}(S_n, 2) = 0$ for all $n \ge 1$). For $k = 3$, the reverse strategy wins for every $n \ge 3$. For $k = 4$, the move-by-move reverse strategy wins at $n = 4$, fails at small $n \in \{5, 6, 7, 8, 9\}$ (at $n = 6$, $S_6$ is itself an $\mathcal{N}$-position; at $n \in \{5, 7, 8, 9\}$, $S_n$ is a $\mathcal{P}$-position where the reverse reply can lose), and then **wins for every $n \ge 10$** (Theorem 6.13, via minimal monotone-forcing set $B_4$).
- **Open for general $k \ge 5$:** Beyond $k = 4$, Conjecture 2.9 remains open, including whether Player II's reverse strategy always succeeds once $n$ exceeds the relevant small-$n$ monotone-forcing obstructions.

From the abstract of arXiv:2603.16004: "We conjecture that it is a winning strategy for all $k$ and $n$ sufficiently large."

## Lean statement

Formalized in [ReverseReplyWinningStrategyForThePermuta.lean](../../Boundless/Problems/Curated/ReverseReplyWinningStrategyForThePermuta.lean) via:

- Classical pattern containment [`ContainsPattern`](../../Boundless/Problems/Curated/ReverseReplyWinningStrategyForThePermuta.lean#L37-L39), avoidance [`AvoidsSet`](../../Boundless/Problems/Curated/ReverseReplyWinningStrategyForThePermuta.lean#L42-L43), and legal moves [`IsLegalMove`](../../Boundless/Problems/Curated/ReverseReplyWinningStrategyForThePermuta.lean#L46-L47) on `Equiv.Perm (Fin n)` and `Equiv.Perm (Fin k)`;
- Pattern reversal [`revPerm`](../../Boundless/Problems/Curated/ReverseReplyWinningStrategyForThePermuta.lean#L50-L51) and inductive winning predicate [`ReverseStrategyWinsFrom`](../../Boundless/Problems/Curated/ReverseReplyWinningStrategyForThePermuta.lean#L56-L62);
- Target proposition [`ReverseStrategyWinsPAP`](../../Boundless/Problems/Curated/ReverseReplyWinningStrategyForThePermuta.lean#L66-L67), together with sanity theorems [`revPerm_involutive`](../../Boundless/Problems/Curated/ReverseReplyWinningStrategyForThePermuta.lean#L70-L72) and [`legalMove_not_mem`](../../Boundless/Problems/Curated/ReverseReplyWinningStrategyForThePermuta.lean#L76-L80).

## Sources

- Henning Ulfarsson, *A Permutation Avoidance Game with Reverse Replies and Monotone Traps*, [arXiv:2603.16004](https://arxiv.org/abs/2603.16004) (v1, March 2026, Definition 1.1 & Section 2 Conjecture 2.9).
