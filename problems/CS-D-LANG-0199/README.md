# Counter-Free Higher-Dimensional Automata for Aperiodic Regular Pomset Languages

## Question

Let $\Sigma$ be a finite alphabet and let $\mathsf{iiPoms}_{\le k}$ denote the category of interval partially ordered multisets (pomsets) over $\Sigma$ with source and target interfaces and concurrency dimension at most $k$, under gluing composition $*$. A **higher-dimensional automaton** (HDA) $X$ is a finite precubical set equipped with concurrency-list labels $\mathrm{ev}: X \to \mathsf{CList}$ and lower/upper face maps $\delta_A^0, \delta_A^1$ satisfying the precubical identities, together with initial and accepting cell sets $\bot, \top \subseteq X$. Its accepted language $\mathrm{Lang}(X) \subseteq \mathsf{iiPoms}_{\le k}$ is always downward-closed with respect to subsumption $\sqsubseteq$ (making events more concurrent).

For any cell $x \in X[U]$ and pomset $P \in \mathsf{iiPoms}(U, V)$, let $d(x, P)$ denote the set of cells reachable from $x$ by paths in $X$ evaluating to $P$. Extending Diekert–Gastin's notion of counter-free non-deterministic automata, Erlich, Ledent, and Ziemiański define an HDA $X$ to be **counter-free** if there exists $n \in \mathbb{N}$ such that for every interface $U$, cell $x \in X[U]$, and endomorphism $P \in \mathsf{iiPoms}(U, U)$,
$$d(x, P^{n+1}) = d(x, P^n).$$
They prove that any language accepted by a counter-free HDA is recognized by a finite aperiodic category (equivalently, definable in first-order logic $\mathrm{FO}$ over pomsets).

**Open Problem (`LIPIcs.CONCUR.2026.32` / `arXiv:2605.25253`, Section 5.1 Conjecture 36 & Section 6, p. 17):** Does the converse hold—namely, is every downward-closed pomset language $L \subseteq \mathsf{iiPoms}_{\le k}$ recognized by a finite aperiodic category (equivalently, every regular $\mathrm{FO}$-definable pomset language) accepted by a counter-free higher-dimensional automaton?

## Known

- **Myhill–Nerode and algebraic recognizability:** Erlich, Ledent, and Ziemiański (`arXiv:2605.25253` / CONCUR 2026, Theorem 13) prove that a pomset language $L \subseteq \mathsf{iiPoms}_{\le k}$ is regular (accepted by a finite HDA) if and only if it is downward-closed and recognized by a functor $\mathsf{iiPoms}_{\le k} \to \mathcal{C}$ into a finite category $\mathcal{C}$.
- **McNaughton–Papert for HDAs:** Using Starter–Terminator ($\mathrm{ST}$) decompositions and Clément–Erlich–Ledent's Kamp theorem (`LIPIcs.CSL.2026.43`, `arXiv:2410.12493`), Erlich et al. prove that $L \subseteq \mathsf{iiPoms}_{\le k}$ is definable in $\mathrm{FO}$ if and only if it is recognized by a finite aperiodic category (and if and only if it is recognized by a counter-free $\mathsf{iiPoms}_{\le k}$-module).
- **Obstacle from downward-closure and missing faces:** Every language accepted by a counter-free HDA is aperiodic (`arXiv:2605.25253`, Proposition 35). However, turning an aperiodic $\mathsf{iiPoms}_{\le k}$-module into an HDA via the canonical suffix presentation adds supplementary lower-face cells to satisfy the precubical axioms, which can introduce non-trivial counters even on aperiodic languages (`arXiv:2605.25253`, Section 5.2), e.g., $L = \left[\begin{smallmatrix} a \\ b \end{smallmatrix}\right]\!\downarrow b^* + a$.
- Related 2026 works on HDA bisimulations (`arXiv:2608.14117`, CONCUR 2026) and geometric logic (`arXiv:2611.33838`, Nov 2026) do not resolve Conjecture 36.

In the primary source ([arXiv:2605.25253](https://arxiv.org/abs/2605.25253)), the authors state verbatim: "Higher-dimensional automata (HDA) are a model of concurrency that models simultaneous execution of events using higher dimensional cells."

## Sources

- Enzo Erlich, Jérémy Ledent, and Krzysztof Ziemiański, "Algebraic Characterization of FO-Definable Languages of Higher-Dimensional Automata", CONCUR 2026 (LIPIcs 391:32), [arXiv:2605.25253](https://arxiv.org/abs/2605.25253), Sections 2–6.
- Emily Clement, Enzo Erlich, and Jérémy Ledent, "Kamp Theorem for Pomset Languages of Higher Dimensional Automata", CSL 2026 (`LIPIcs.CSL.2026.43`), [arXiv:2410.12493](https://arxiv.org/abs/2410.12493).
