# Complexity of Multiset Equality of GapP Values Under Linear Cut Regimes

## Question

Let $A_1, B_1, A_2, B_2$ be Boolean circuits taking $(p, y) \in \{0,1\}^t \times \{0,1\}^{N-t}$, defining $\mathsf{GapP}$ functions $f(p) = \#\{y : A_1(p,y) = 1\} - \#\{y : B_1(p,y) = 1\}$ and $g(p) = \#\{y : A_2(p,y) = 1\} - \#\{y : B_2(p,y) = 1\}$. When both $t$ and $N - t$ grow linearly in $N$, is deciding whether the multisets $\{\!\{f(p)\}\!\}_{p \in \{0,1\}^t}$ and $\{\!\{g(p)\}\!\}_{p \in \{0,1\}^t}$ coincide in $\mathsf{C_=P}$, or is it hard for a class strictly above $\mathsf{C_=P}$?

## Known

From the source abstract (arXiv:2612.12703):

> "Two randomized programs can produce identically distributed outputs while committing to them at different moments: one reads its answer off the first coin, the other off the last."


- In *Causal distance: comparing randomized computations that must be matched in time* (`arXiv:2612.12703v1`, Section 7, Problem 2), Sebastian Ben Daniel isolates multiset equality of $\mathsf{GapP}$ values as the general counting generalization of single-cut causal equivalence (`Theorem 5.4` and `Conjecture 7.1`), where subtree acceptance counts correspond to the special case $B_1 = B_2 \equiv 0$ of nonnegative $\#\mathsf{P}$ counts.
- In `Theorem 5.4` (`arXiv:2612.12703v1`), Ben Daniel shows that single-cut equivalence of circuits is $\mathsf{C_=P}$-hard (already at $t = 1$ for balanced circuits) and lies in $\mathsf{C_=P}^{\mathsf{C_=P}}$, and proves $\mathsf{C_=P}$-completeness whenever $t = O(\log N)$ or $N - t = O(\log N)$.
- When $f$ and $g$ are themselves explicitly computable by polynomial-time integer-output circuits, `Theorem 5.4(a)` places multiset coincidence in $\mathsf{C_=P}$. By contrast, when $f$ and $g$ are $\mathsf{GapP}$ functions and both $t$ and $N - t$ are linear in $N$, `Theorem 5.4(c)` gives a query-threshold-degree lower bound between $2^{n/2}/\sqrt{n}$ and $O(2^{n/2}\sqrt{n})$ at $t = N - t = n$, yielding an oracle separation against $\mathsf{PP}$ (and hence $\mathsf{C_=P}$): any proof of membership in $\mathsf{C_=P}$ must be non-relativizing.

## Sources

- Sebastian Ben Daniel (2026), *Causal distance: comparing randomized computations that must be matched in time* ([arXiv:2612.12703v1](https://arxiv.org/abs/2612.12703)), Section 5, Theorem 5.4, and Section 7, Problem 2.
- Sebastian Ben Daniel (2026), *The complexity of causal distance between randomized computations* ([arXiv:2612.12708v1](https://arxiv.org/abs/2612.12708)).
