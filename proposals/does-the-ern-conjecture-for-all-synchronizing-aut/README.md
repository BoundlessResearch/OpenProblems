# Does the Černý conjecture for all synchronizing automata follow from its restriction to planar automata (Montoya–Nolasco planar-equivalence conjecture)?

## Question

A complete deterministic automaton on $n\ge 1$ states over a finite alphabet is synchronizing if some word sends every state to one state. Its underlying graph is the simple undirected graph on the states in which two distinct states are adjacent when some letter maps one to the other; the automaton is planar if this graph is planar. The Černý conjecture asserts that every synchronizing $n$-state automaton has a reset word of length at most $(n-1)^2$. Montoya and Nolasco's planar-equivalence conjecture: the Černý conjecture holds for all synchronizing automata if and only if it holds for all synchronizing planar automata. Is this equivalence true? (Only the implication from the planar case to the general case is nontrivial.)

## Known

Montoya and Nolasco ("On the synchronization of planar automata", LATA 2018, arXiv:1612.04462) write: "We conjecture that Černy's conjecture holds true, if and only if, it holds true for planar automata." Their motivation is that the known families of slowly synchronizing automata are planar, and they give evidence that planar automata are representative of the algorithmic hardness of synchronization. It is stated as a conjecture and no proof of the reduction is known (checked December 2026 by arXiv searches with a title query on planar automata and an abstract query combining planar, Černý and synchronization, plus a web search). Relation to the site: this is a reduction statement about the Černý conjecture itself (CS-D-LANG-0002, "How short can a reset word be?"), not a restricted-class instance. The nearest entries state the Černý bound for other subclasses: a related open problem (one-cluster automata), CS-D-LANG-0075 (Eulerian automata, Szykuła–Vorel), a related open problem (strongly connected aperiodic automata), CS-H-NLP-0006 and CS-D-LANG-0121 (completely reachable automata). None states the planar-equivalence reduction, and a proof of the Černý conjecture for planar automata alone would not by itself answer this entry, which asks for the reduction.

## Sources

- [On the synchronization of planar automata](https://arxiv.org/abs/1612.04462)
- [On the Synchronization of Planar Automata (LATA 2018)](https://link.springer.com/chapter/10.1007/978-3-319-77313-1_7)
