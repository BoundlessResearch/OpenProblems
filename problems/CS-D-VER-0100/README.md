# Existence of Polynomial-State Separation Automata for Parity Games

## Question

Does there exist a polynomial-state family of deterministic safety automata separating $\mathrm{EvenCycles}_{n,d}$ from $\mathrm{OddCycles}_{n,d}$ over the alphabet $[n] \times [d]$? Specifically, do there exist constants $c, k \in \mathbb{N}$ such that for all $n, d \ge 1$, there exists a deterministic finite automaton $A$ with at most $c(n + d)^k$ states and a designated state $q_{\mathrm{accept}}$ such that $A$ reaches $q_{\mathrm{accept}}$ on every infinite vertex-priority sequence arising from an infinite path in an *even* priority digraph on $\le n$ vertices with priorities in $\{1, \dots, d\}$, and never reaches $q_{\mathrm{accept}}$ on any sequence arising from an *odd* priority digraph on $\le n$ vertices?

## Known

- Czerwiński, Daviaud, Fijalkow, Jurdziński, Lazić, and Parys (2019) showed that all recent quasi-polynomial-time parity game algorithms reduce parity games to reachability games via deterministic safety automata separating $\mathrm{EvenCycles}_{n,d}$ from $\mathrm{OddCycles}_{n,d}$, and that any automaton solving the stronger task of separating $\mathrm{LimSupEven}_{n,d}$ from $\mathrm{OddCycles}_{n,d}$ must contain a universal tree and therefore requires $n^{\Omega(\log d)}$ states.
- For separating $\mathrm{EvenCycles}_{n,d}$ from $\mathrm{OddCycles}_{n,d}$ directly (without strengthening to $\mathrm{LimSupEven}_{n,d}$), no super-linear lower bound better than $\Omega(n)$ is known in general, while constructing a polynomial-state separation automaton would immediately yield a polynomial-time algorithm for parity games.
- Kozachinskiy and Vyalyi (`arXiv:1902.07175v3`, 2019) proved an $\exp(\Omega(n^5 / t^4))$ state lower bound even for $d = 2$ under time restriction $t$ (requiring acceptance within prefix length $t$), whereas for $d = 2$ without tight time restrictions a simple $(n + 2)$-state automaton accepting after seeing $n + 1$ priority-$2$ edges separates $\mathrm{EvenCycles}_{n,2}$ from $\mathrm{OddCycles}_{n,2}$ in $O(n^2)$ steps.

From the abstract of arXiv:1902.07175: "It is open whether a polynomial-state separation automaton exists."

## Lean statement

Formalized in [SE962.lean](../../Boundless/Problems/Curated/SE962.lean) via:

- [`PriorityDigraph`](../../Boundless/Problems/Curated/SE962.lean#L51-L52), [`cycleMaxPrio`](../../Boundless/Problems/Curated/SE962.lean#L94-L95), and [`IsSimpleCycle`](../../Boundless/Problems/Curated/SE962.lean#L99-L103) modeling edge-labeled priority digraphs on at most $n$ vertices (`Fin n`) with priorities $\{1, \dots, d\}$ (`p.val + 1`) and simple directed cycles;
- [`IsEvenGraph`](../../Boundless/Problems/Curated/SE962.lean#L106-L108), [`IsOddGraph`](../../Boundless/Problems/Curated/SE962.lean#L111-L113), [`IsInfinitePathIn`](../../Boundless/Problems/Curated/SE962.lean#L117-L118), [`EvenCycles`](../../Boundless/Problems/Curated/SE962.lean#L122-L123), and [`OddCycles`](../../Boundless/Problems/Curated/SE962.lean#L127-L128) matching Section 1.2 of `arXiv:1902.07175v3`;
- [`DetSafetyAutomaton`](../../Boundless/Problems/Curated/SE962.lean#L134-L137), [`runAutomaton`](../../Boundless/Problems/Curated/SE962.lean#L140-L143), [`ReachesAccept`](../../Boundless/Problems/Curated/SE962.lean#L146-L148), [`Separates`](../../Boundless/Problems/Curated/SE962.lean#L152-L154), and [`PolyStateSeparationAutomatonExists`](../../Boundless/Problems/Curated/SE962.lean#L161-L164) asserting `∃ c k, ∀ n ≥ 1, ∀ d ≥ 1, ∃ Q (instQ : Fintype Q) (A : DetSafetyAutomaton Q n d), @Fintype.card Q instQ ≤ c * (n + d)^k ∧ Separates n d A`.
- Sanity theorems prove general disjointness [`evenCycles_not_oddCycles`](../../Boundless/Problems/Curated/SE962.lean#L270-L312) / [`evenCycles_disjoint_oddCycles`](../../Boundless/Problems/Curated/SE962.lean#L314-L317) for all $n, d$, concrete non-emptiness and disjointness [`cycles_2_2_nonempty_and_disjoint`](../../Boundless/Problems/Curated/SE962.lean#L329-L367) for $n = 2, d = 2$, and full separation [`countTwoAuto2_separates`](../../Boundless/Problems/Curated/SE962.lean#L410-L686) by the explicit 4-state counter automaton [`countTwoAuto2`](../../Boundless/Problems/Curated/SE962.lean#L372-L381).

## Sources

- Alexander Kozachinskiy and Mikhail Vyalyi, *An application of communication complexity, Kolmogorov complexity and extremal combinatorics to parity games*, [arXiv:1902.07175](https://arxiv.org/abs/1902.07175) (Abstract, Sections 1.1–1.3).
