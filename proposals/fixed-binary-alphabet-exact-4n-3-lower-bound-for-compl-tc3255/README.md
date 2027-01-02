# Fixed Binary-Alphabet Exact 4n-3 Lower Bound for Complementing Two-Way Deterministic Finite Automata

## Question

Resolve the open problem **Fixed Binary-Alphabet Exact 4n-3 Lower Bound for Complementing Two-Way Deterministic Finite Automata** in Formal Languages and Automata Theory — Two-Way Automata State Complexity. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch749D4D6.Domain6.TC3255_BinaryAlphabet2DFAComplementLowerBound` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3255` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Sudais Arif (2026-12-23), arXiv:2612.39593v1 [cs.FL; cs.CC], The Exact State Complexity of Complementing Two-Way Deterministic Finite Automata (https://arxiv.org/abs/2612.39593) in Formal Languages and Automata Theory — Two-Way Automata State Complexity.

Background from the primary source abstract: Every $n$-state two-way deterministic finite automaton has a complement with at most $4n-3$ states that halts on every input. For each $n\ge93$ we give a language of state complexity $n$ whose complement requires all $4n-3$ states, even if the complementing automaton may loop. The alphabet of our example is finite and grows with $n$. We use the model of Geffert, Mereghetti, and Pighizzini, in which reaching a final state anywhere on the tape suffices for acceptance. We improve their upper bound from $4n$ to $4n-3$ states. For the lower bound we show how a complementing automaton must represent permutations on an input interval. A group argument identifies the paths carrying the permutations. We then count the states these paths use at individual tape cells. One step uses an exhaustive calculation on permutations of five elements.

Verbatim excerpt from the primary source abstract: "One step uses an exhaustive calculation on permutations of five elements."

## Sources

- [The Exact State Complexity of Complementing Two-Way Deterministic Finite Automata (arXiv:2612.39593)](https://arxiv.org/abs/2612.39593)
