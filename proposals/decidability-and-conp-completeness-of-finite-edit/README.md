# Decidability and coNP-Completeness of Finite Edit Distance Between a DFA and a DPDA

## Question
Given a deterministic finite automaton (DFA) $\mathcal{A}$ and a deterministic pushdown automaton (DPDA) $\mathcal{B}$ over a finite alphabet $\Sigma$, is the finite edit distance problem $\mathrm{FED}(\mathrm{DFA}, \mathrm{DPDA})$—deciding whether there exists a finite bound $k \in \mathbb{N}$ such that every word $w \in L(\mathcal{A})$ has Levenshtein edit distance at most $k$ to some word $w' \in L(\mathcal{B})$—decidable, and in particular $\mathrm{coNP}$-complete?

## Known
Chatterjee, Henzinger, Ibsen-Jensen, and Otop (ICALP 2015 / LMCS 2017, arXiv:1504.08259) characterize decidability and complexity across almost all pairs $\mathrm{FED}(\mathcal{C}_1, \mathcal{C}_2)$ among $\mathrm{DFA}$, $\mathrm{NFA}$, $\mathrm{DPDA}$, and $\mathrm{PDA}$: $\mathrm{FED}(\mathrm{DFA}, \mathrm{DFA})$ and $\mathrm{FED}(\mathrm{NFA}, \mathrm{DFA})$ are decidable in polynomial time, $\mathrm{FED}(\mathrm{NFA}, \mathrm{NFA})$ is $\mathrm{PSpace}$-complete, $\mathrm{FED}(\mathrm{DFA}, \mathrm{PDA})$ is undecidable, and $\mathrm{FED}(\mathrm{DPDA}, \mathrm{DFA})$ is $\mathrm{P}$-complete. For $\mathrm{FED}(\mathrm{DFA}, \mathrm{DPDA})$, they prove $\mathrm{coNP}$-hardness, leaving decidability and $\mathrm{coNP}$-completeness (Conjecture 5.3) as the sole open case in the table.

In the primary source ([arXiv:1504.08259](https://arxiv.org/abs/1504.08259)), the authors state verbatim: "The problem of computing edit distance to a pushdown automaton is undecidable, and in practice, the interesting question is to compute the edit distance from a pushdown automaton (the implementation, a standard model for programs with recursion) to a regular language (the specification)."

## Sources
- Krishnendu Chatterjee, Thomas A. Henzinger, Rasmus Ibsen-Jensen, and Jan Otop, *Edit Distance for Pushdown Automata*, arXiv:1504.08259v4 (LMCS 2017), Section 5, Conjecture 5.3 (`https://arxiv.org/abs/1504.08259`).
