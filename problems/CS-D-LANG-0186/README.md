# Is every extremal synchronizing automaton simple? (Rodaro–Venturi Conjecture 7.21)

## Question

Let $A$ be a complete deterministic finite automaton on $n\ge 2$ states over a finite alphabet. Call $A$ extremal if it is synchronizing and its shortest reset (synchronizing) word has length exactly $(n-1)^2$, attaining the Černý lower bound. Call $A$ simple if its only congruences (equivalence relations on states preserved by every input letter) are the equality relation and the universal relation. Is every extremal automaton simple?

## Known

Rodaro and Venturi (arXiv:2509.17992v2, "The hereditariness problem for the Černý conjecture") state this as Conjecture 7.21, verbatim "Any extremal automaton is simple." They do not prove it; it is motivated by the fact that all known extremal automata are simple (trivial congruence lattice). The question is auxiliary to, and tied to, the Černý conjecture, which asserts that every synchronizing $n$-state automaton has a reset word of length at most $(n-1)^2$ (CS-D-LANG-0002, "how short can a reset word be?"). It is distinct from the lifting / hereditariness conjecture of the same paper. Related reset-threshold entries: the Szykuła–Vorel Eulerian conjecture (CS-D-LANG-0075) and the one-cluster $(n-1)^2$ bound. arXiv searches in December 2026 found no resolution.

## Sources

- [The hereditariness problem for the Černý conjecture](https://arxiv.org/abs/2509.17992)
