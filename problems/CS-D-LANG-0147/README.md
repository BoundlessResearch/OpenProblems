# Is word-language equivalence of deterministic second-order pushdown automata (2-DPDA) decidable?

## Question

A deterministic order-$k$ pushdown automaton operates on nested order-$k$ stacks with the standard swap, push and pop operations (subject to the usual bottom-of-stack and order constraints), reads input by final-state acceptance, and is deterministic: for each (control state, top stack symbol) there is at most one applicable transition per input letter, and an $\varepsilon$-transition excludes any reading transition. Two such automata over a common input alphabet are language-equivalent if they accept the same set of finite words. Is it decidable, given two deterministic second-order ($k=2$) pushdown automata, whether they are language-equivalent?

## Known

Petr Jancar and Jiri Srba, "Note on Undecidability of Bisimilarity for Second-Order Pushdown Processes" (arXiv:1303.0780), state on p. 1: "The decidability question for equivalence of deterministic nth-order PDA, where n >= 2, seems to be open so far." For first-order deterministic pushdown automata, language equivalence was proved decidable by Sénizergues (1997; Gödel Prize 2002); its complexity is the subject of the site entry CS-F-CPLX-0045 ("The complexity of DPDA language equivalence"), which is the order-1 case and is distinct from this order-2 question. arXiv and web searches in December 2026 found no resolution of the order-2 (or higher-order) case.

## Sources

- [Note on Undecidability of Bisimilarity for Second-Order Pushdown Processes](https://arxiv.org/abs/1303.0780)
