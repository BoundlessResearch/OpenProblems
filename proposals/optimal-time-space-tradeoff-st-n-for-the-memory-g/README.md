# Optimal Time-Space Tradeoff ST = Ω̃(n²) for the Memory Game in General Branching Programs

## Question

In the single-player *Memory Game*, a valid deck of $2n$ face-down cards consists of $n$ distinct pairs bearing identical pictures from an alphabet $[R]$ ($R \ge n$). An algorithm is modeled as a general $R$-way layered branching program of length $T$ and width at most $2^S$ (representing time $T$ and space $S$ bits): each vertex queries one card index $i \in [2n]$, branches on the revealed symbol $x_i \in [R]$, and emits matched pairs $(i, j, v)$ along edges. A branching program solves the game if on every valid deck it outputs all $n$ matching pairs.

Conjecture of Chakrabarti and Chen (`arXiv:1712.01330v2`, Abstract & Section 1):
Does every general $R$-way branching program of length $T$ and width at most $2^S$ that clears all valid $n$-pair Memory Game decks obey the optimal time-space tradeoff
$$S \cdot T = \widetilde{\Omega}(n^2) \, ?$$
Specifically, do there exist constants $c > 0$, $k \ge 0$, and $N_0$ such that $c \cdot S \cdot T \cdot (\log_2 n + 1)^k \ge n^2$ for all $n \ge N_0$ and $R \ge n$?

## Known

From the source abstract (arXiv:1712.01330):

> "A single-player game of Memory is played with $n$ distinct pairs of cards, with the cards in each pair bearing identical pictures."


- **Optimal bound in equality-comparison models**: Chakrabarti and Chen (`arXiv:1712.01330v2`, January 2018) proved that in the weaker comparison model where card pictures can only be compared for equality, every strategy requires $S T = \Omega(n^2 \log n)$, matching a simple $O(n^2 \log n / S)$ algorithm across the tradeoff curve.
- **Borodin–Cook barrier in general branching programs**: In the unrestricted $R$-way branching program model, Chakrabarti and Chen proved $S T^2 = \Omega(n^3)$ by combining the counting argument of Borodin and Cook with a probabilistic concentration step, leaving a polynomial gap below $ST = \widetilde{\Omega}(n^2)$.
- **Status through December 2026**: Subsequent time-space tradeoff literature—such as Yu and Zhan (`arXiv:2306.15817v1`, June 2023), which explicitly cites the Memory Game among multi-output problems whose known lower bounds reflect the Borodin–Cook $ST^2 = \Omega(n^3)$ method—and searches across arXiv through December 2026 confirm that improving $S T^2 = \Omega(n^3)$ to $S T = \widetilde{\Omega}(n^2)$ in general branching programs remains open.

## Sources

- Amit Chakrabarti and Yining Chen, *Time-Space Tradeoffs for the Memory Game*, [`arXiv:1712.01330v2`](https://arxiv.org/abs/1712.01330) (January 2018; Dartmouth CS Technical Report TR2018-860; Abstract and Section 1).
- Huacheng Yu and Wei Zhan, *Randomized vs. Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions*, [`arXiv:2306.15817v1`](https://arxiv.org/abs/2306.15817) (June 2023).
