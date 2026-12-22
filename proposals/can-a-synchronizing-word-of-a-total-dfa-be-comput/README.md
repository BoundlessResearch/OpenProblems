# Can a synchronizing word of a total DFA be computed in NC?

## Question

A total DFA $\mathcal A=(Q,\Sigma,\delta)$ with $|Q|=n$ and $|\Sigma|=m$ is synchronizing if some word $w\in\Sigma^*$ maps every state to one state, $|\delta(Q,w)|=1$ (a word of rank one). Is there a logspace-uniform family of Boolean circuits of polynomial size and polylogarithmic depth (an $\mathsf{FNC}$ algorithm) that, given a synchronizing total DFA, outputs a synchronizing word for it?

## Known

Kiefer and Ryzhikov (Spectral and Combinatorial Methods for Efficiently Computing the Rank of Unambiguous Finite Automata, LMCS 22(3):10, 2026, Sec. 2.1) recall that checking whether a total DFA has rank one is NL-complete and can be done in $O(mn^2)$ time, that a total DFA of rank $r$ has a word of rank $r$ of length at most $(n-r)^3/6+O((n-r)^2)$, and that for $r=1$ such a word can be found in $O(n^3+mn^2)$ time and $O(n^2)$ space (Eppstein, Reset sequences for monotonic automata, SIAM J. Comput. 1990). They show that the minimum rank of an unambiguous automaton can be computed in NC, and in Sec. 8 write: "In [Epp90], it was asked if a word of rank one for a total DFA can be found in NC. Similarly, can a matrix of minimum rank for a total DFA be computed in NC?" The known word-constructing algorithms merge states one pair at a time and are inherently sequential (their Sec. 2.6). Related site entries: reset-word length and the Černý conjecture (CS-D-LANG-0002, CS-D-LANG-0075), the time to decide synchronizability (CS-D-VER-0020), and NC search problems such as planar matching (CS-A-PAR-0019). arXiv and web searches in December 2026 found no NC algorithm.

## Sources

- [Spectral and Combinatorial Methods for Efficiently Computing the Rank of Unambiguous Finite Automata](https://lmcs.episciences.org/19531/pdf)
