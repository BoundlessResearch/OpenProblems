# Is the alternating-quantifier hierarchy of subshifts recognized by plane-walking automata strict?

## Question

A plane-walking automaton (Salo-Törmä) is the two-dimensional analogue of a 4-way finite automaton: a finite-state device that walks over a configuration $x\in\Sigma^{\mathbb{Z}^2}$ by cardinal moves and defines the subshift of configurations it accepts from every cell. Hellouin de Menibus and Perrotin extend the model with nondeterminism and alternating existential/universal quantifiers, stratifying the recognized subshifts into an alternation hierarchy ($\Sigma_n/\Pi_n/\Delta_n$) indexed by the number of permitted quantifier alternations. Is this hierarchy strict: for every level $n$, is there a subshift recognized with $n+1$ alternations but not with $n$?

## Known

Hellouin de Menibus and Perrotin (arXiv:2409.08024, accepted to STACS 2025) show that the subshifts recognized by (alternating) plane-walking automata form a strict subclass of the sofic subshifts, that the existential and universal nondeterministic classes are incomparable and both strictly larger than the deterministic class (so the hierarchy does not collapse past level 1), and define the full alternating-quantifier hierarchy, writing that they define it "which we conjecture to be strict". Strictness beyond level 1, noted as open even for finite-word analogues, is the content of the conjecture. The nearest site entry, CS-F-LOG-0052 (hyperfiniteness of Borel graphs), is unrelated. Searches of arXiv and the web in December 2026 found no resolution.

## Sources

- [Subshifts defined by nondeterministic and alternating plane-walking automata](https://arxiv.org/abs/2409.08024)
