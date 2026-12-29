# Is language equivalence of deterministic hierarchical automata decidable in polynomial time?

## Question

A hierarchical automaton consists of modules $K_0,\dots,K_{m-1}$; module $K_i$ has nodes, entry, exit and final nodes, and boxes mapped to modules $K_j$ with $j>i$; edges carry letters, go from a node or a return $(b,\mathit{ex})$ to a node or a call $(b,\mathit{en})$, and the language is that of the (exponential-size) flat expansion. The automaton is deterministic (a DHA) when the expansion is a DFA: the top module has one entry node, each node or return has at most one outgoing $a$-edge for each letter $a$, and a return $(b,\mathit{ex})$ with an $a$-edge requires that $\mathit{ex}$ has no $a$-edge inside the module of $b$. Given two DHAs $M_1,M_2$ over the same alphabet, can one decide in polynomial time whether $L(M_1)=L(M_2)$?

## Known

Alur, "Formal Analysis of Hierarchical State Machines" (Verification: Theory and Practice, LNCS 2772, 2003; the cited version is by Alur alone), Section 3.2 after Proposition 9, quoted verbatim: "For DHAs, language equivalence can be solved in Pspace, but its complexity is sandwiched somewhere between that of the Ptime universality problem and the Pspace language inclusion problem. It remains open to determine its exact complexity." Proposition 9: for DHAs universality is P-complete and inclusion is PSPACE-complete; emptiness of the intersection of two hierarchical automata is PSPACE-complete (Proposition 7); for nondeterministic hierarchical automata universality and equivalence are EXPSPACE-complete (Proposition 8). Equality of straight-line programs (compressed words), which is in P, is only a special case. The question has two natural outcomes: membership in P or PSPACE-completeness. Related site entries: CS-D-LANG-0118 (copyless streaming string transducer equivalence) and CS-D-LANG-0044 (other models). arXiv queries (ti:hierarchical with "language equivalence"; "hierarchical state machines" with equivalence) and a web search in December 2026 found no resolution.

## Sources

- [Formal Analysis of Hierarchical State Machines](https://www.cis.upenn.edu/~alur/Zohar03.pdf)
