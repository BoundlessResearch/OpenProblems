# Does every strongly connected aperiodic $n$-state synchronizing automaton have a reset word of length at most $n-1$?

## Question

A complete deterministic finite automaton on state set $\{1,\dots,n\}$ over an alphabet of $k\ge1$ letters is aperiodic if its transition monoid contains no nontrivial subgroup, equivalently if for every state $q$, word $w$ and integer $m\ge1$, $q\cdot w^m=q$ implies $q\cdot w=q$. It is strongly connected if every state is reachable from every other under some word. A word $w$ is a reset (synchronizing) word if it sends all states to a single common state. Does every strongly connected aperiodic $n$-state automaton ($n\ge1$) admit a reset word of length at most $n-1$?

## Known

Every strongly connected aperiodic automaton is synchronizing. Trahtman (2007) proved a reset-threshold upper bound of $n(n-1)/2$ for this class, later tightened to $\lfloor n(n+1)/6\rfloor$. Volkov, "List of Results on the Černý Conjecture and Reset Thresholds for Synchronizing Automata" (arXiv:2508.15655, 21 Aug 2025), Class B2, writes: "No examples of strongly connected aperiodic n-state automata are available with reset threshold higher than n−1, and it is conjectured that the reset threshold for such automata does not exceed n−1." The $n-1$ bound has been verified exhaustively up to $n=11$ over binary alphabets and $n=7$ over ternary alphabets; it is open in general, and the survey (current to January 2026) records no proof or counterexample. This is a distinct class in the survey from the other synchronization questions on the site: the general Černý conjecture / reset-word length (CS-D-LANG-0002), the Szykuła–Vorel conjecture for Eulerian automata with bound $(n^2-3)/2$ (CS-D-LANG-0075), the Černý conjecture for one-cluster automata with bound $(n-1)^2$ (which cites the same Volkov survey), and the Černý conjecture for completely reachable automata (CS-H-NLP-0006). arXiv and web searches in December 2026 found no resolution.

## Sources

- [List of Results on the Černý Conjecture and Reset Thresholds for Synchronizing Automata](https://arxiv.org/abs/2508.15655)
