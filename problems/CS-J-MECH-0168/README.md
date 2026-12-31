# Nash-Solvability of Finite n-Person Deterministic Graphical Games on Bidirected Digraphs

## Question

Let $\Gamma$ be a finite $n$-person deterministic graphical (DG) game modeled by a finite directed graph $G = (V, E)$, where each non-terminal position is controlled by one player, every terminal vertex forms its own outcome, all infinite plays merge into a single cyclic outcome $c$, and every player ranks the outcomes arbitrarily. If $G$ is **bidirected**—meaning every non-terminal move is reversible, so $(v', v'') \in E(G) \iff (v'', v') \in E(G)$ whenever neither $v'$ nor $v''$ is terminal—does $\Gamma$ always admit a Nash equilibrium in pure stationary strategies?

## Known

From the source abstract (arXiv:2111.06278):

> "We consider finite $n$-person deterministic graphical (DG) games."


- Nash-solvability in pure stationary strategies holds for all $2$-person DG games ($n = 2$), whereas counterexamples exist for $n \ge 3$ on general non-bidirected digraphs (Boros, Gurvich, Milanič, Oudalov, and Vičič, 2018).
- In *On Nash-solvability of finite $n$-person deterministic graphical games; Catch 22* (`arXiv:2111.06278v1`, Section 1), Gurvich explicitly conjectured that every $n$-person DG game on a finite bidirected digraph is Nash-solvable.
- Butyrin and Gurvich (`arXiv:2406.14587v2`) later constructed a $3$-person counterexample refuting the separate Catch 22 condition `(C22)` from the same paper (`arXiv:2111.06278v1`) on a non-bidirected digraph (with non-reversible moves).
- Subsequent advances establish Nash-solvability for play-once games and terminal games with at most three terminals (Boros, Gurvich, and Makino, `arXiv:2503.17387v1`, March 2025) and reduce bottleneck-path games to DG games (`arXiv:2608.04279v2`, Gorbachev, 2026), while the bidirected DG game conjecture remains open as of December 2026 (alongside the shortest-path bidirected conjecture in `arXiv:2111.07177v1`).

## Sources

- Vladimir Gurvich (2021), *On Nash-solvability of finite n-person deterministic graphical games; Catch 22* ([arXiv:2111.06278v1](https://arxiv.org/abs/2111.06278)), Section 1.
- Bogdan Butyrin and Vladimir Gurvich (2024), *A counterexample to conjecture "Catch 22"* ([arXiv:2406.14587v2](https://arxiv.org/abs/2406.14587)).
- Endre Boros, Vladimir Gurvich, and Kazuhisa Makino (2025), *On Nash Equilibria in Play-Once and Terminal Deterministic Graphical Games* ([arXiv:2503.17387v1](https://arxiv.org/abs/2503.17387)).
