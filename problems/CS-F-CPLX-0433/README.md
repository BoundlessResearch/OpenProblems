# Completeness of Nested k-Cut Equivalence of Circuits for the Equality-Counting Hierarchy

## Question

For every $k \ge 1$, is deciding whether two Boolean circuits on $N$ ordered random bits are equivalent under a nested family of $k$ cuts $0 < c_1 < \cdots < c_k < N$ complete for $\mathsf{E}_k$ under polynomial-time many-one reductions, where the equality-counting hierarchy is defined by $\mathsf{E}_0 = \mathsf{P}$ and $\mathsf{E}_{k+1} = \mathsf{C_=P}^{\mathsf{E}_k}$?

## Known

From the source abstract (arXiv:2612.12703):

> "Two randomized programs can produce identically distributed outputs while committing to them at different moments: one reads its answer off the first coin, the other off the last."


- Given a set of cuts $C \subseteq \{1, \dots, N-1\}$, the $C$-type of a Boolean tree is its count of $1$-leaves when $C = \varnothing$, and otherwise the multiset of $(C \setminus \{\min C\})$-types of its subtrees at the earliest cut $\min C$; zero $C$-cut causal distance $d_C(F, G) = 0$ holds if and only if $F$ and $G$ share the same $C$-type (`arXiv:2612.12703v1`, Section 3.3).
- At rank/cut level $0$ (zero cuts), counting acceptance-count equality of circuits is $\mathsf{C_=P}$-complete; for full type equality (causal distance $d(F, G) = 0$), the problem is $\mathsf{PSPACE}$-complete (`arXiv:2612.12703v1`, Section 3.4 and `arXiv:2612.12708v1`).
- For $k = 1$ (single-cut equivalence, matching the multisets of accepting suffix counts $\{\!\{f(p)\}\!\}_{p \in \{0,1\}^t}$ and $\{\!\{g(p)\}\!\}$), Daniel proves in Theorem 5.4 (`arXiv:2612.12703v1`) that the problem is $\mathsf{C_=P}$-hard (already for $t = 1$ and balanced circuits) and lies in $\mathsf{C_=P}^{\mathsf{C_=P}}$, and is $\mathsf{C_=P}$-complete when $t = O(\log N)$ or $N - t = O(\log N)$.
- Theorem 5.4(c) further establishes an exact threshold degree $2 d_0(2^t, 2^{N-t})$ giving an oracle separation from $\mathsf{PP}$, showing that any proof of $\mathsf{C_=P}$-completeness even for $k = 1$ must be non-relativizing.

## Sources

- Sebastian Ben Daniel (2026), *Causal distance: comparing randomized computations that must be matched in time* ([arXiv:2612.12703v1](https://arxiv.org/abs/2612.12703)), Section 3.3–3.4, Section 5.4, and Section 7, Conjecture 7.1.
- Sebastian Ben Daniel (2026), *The complexity of causal distance between randomized computations* ([arXiv:2612.12708v1](https://arxiv.org/abs/2612.12708)).
