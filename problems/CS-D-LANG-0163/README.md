# Is emptiness of three-way two-dimensional automata over general alphabets in PSPACE?

## Question

A three-way two-dimensional automaton $(Q,\Sigma,\delta,q_0,q_{\mathrm{acc}})$ reads an $m\times n$ array over $\Sigma$ ($m,n\ge1$) surrounded by a boundary symbol $\#$, starting on the upper-left cell; its transition function (deterministic, 2DFA-3W) or relation (nondeterministic, 2NFA-3W) maps a state and the scanned symbol to a new state and a move in $\{D,L,R\}$, and it accepts by entering $q_{\mathrm{acc}}$. Given such an automaton over an arbitrary alphabet, is deciding whether it accepts no array in PSPACE, for deterministic automata and for nondeterministic automata?

## Known

Smith and Salomaa, "Decision Problems for Restricted Variants of Two-Dimensional Automata" (arXiv:1904.11100), Section 3, quoted verbatim: "The question of whether emptiness of deterministic or nondeterministic three-way two-dimensional automata over general alphabets is in PSPACE remains open." Emptiness is decidable (Petersen 1995) by an algorithm that does not work in polynomial space; for deterministic three-way automata it is PSPACE-hard, since emptiness of two-way one-dimensional DFAs is PSPACE-hard, so a positive answer gives PSPACE-completeness. Over a unary alphabet emptiness of three-way automata is NP-complete (their Theorem 5), and emptiness of two-way nondeterministic two-dimensional automata is in P (Theorem 6). Smith, "Complexity of Universality and Related Decision Problems for Unary Two-Dimensional Automata" (arXiv:2606.31974, June 2026) treats only unary models and does not settle the general-alphabet question. The source asks about both the deterministic and the nondeterministic case; membership for nondeterministic automata implies it for deterministic ones. Related site entries: CS-D-LANG-0133 (unambiguous recognizable picture languages). arXiv queries ("two-dimensional automata" with emptiness; ti:two-dimensional with ti:automata) and a web search in December 2026 found no resolution.

## Sources

- [Decision Problems for Restricted Variants of Two-Dimensional Automata](https://arxiv.org/abs/1904.11100)
- [Complexity of Universality and Related Decision Problems for Unary Two-Dimensional Automata](https://arxiv.org/abs/2606.31974)
