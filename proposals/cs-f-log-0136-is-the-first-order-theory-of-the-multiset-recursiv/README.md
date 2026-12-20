# Is the first-order theory of the multiset recursive path ordering with a total precedence decidable?

## Question

Let $\Sigma$ be a finite ranked signature with at least one constant, $>$ a total precedence on $\Sigma$, and $\succ$ the recursive path ordering with multiset status for all symbols on the set $T(\Sigma)$ of ground terms. Is the first-order theory of the structure $(T(\Sigma),\succ,=)$ (formulas built from $s=t$ and $s\succ t$ between terms with variables, using Boolean connectives and quantifiers over $T(\Sigma)$) decidable?

## Known

Zhang, Sipma and Manna (The Decidability of the First-order Theory of Knuth-Bendix Order, CADE-20, 2005, p. 2) write: "The decidability of the first-order theory of RPO in case of total precedence remains open." The remarks of RTA LooP problem #24 also ask "whether the first-order theory of total recursive path orderings is decidable". Known: the existential fragment of RPO with a total precedence is decidable (Comon 1990; Jouannaud and Okada 1991; NP-complete by Nieuwenhuis 1993 and Narendran, Rusinowitch and Verma); the first-order theory of the lexicographic path ordering is undecidable (Comon and Treinen, TCS 1997); for RPO with a partial precedence the theory is undecidable (Treinen 1992); for unary signatures it is decidable (Narendran and Rusinowitch); and Zhang, Sipma and Manna prove the first-order theory of the Knuth-Bendix order decidable. Related entries: satisfiability of total LPO constraints with irreducibility constraints (RTA #89, CS-F-LOG-0083) and confluence of ordered rewriting (RTA #64, CS-D-LANG-0080). arXiv searches (titles with "path ordering" and theory or decidability; abstracts with "recursive path ordering" and "first-order theory", and with "total precedence") and a web search in December 2026 found no resolution.

## Sources

- [The Decidability of the First-order Theory of Knuth-Bendix Order](https://theory.stanford.edu/~sipma/papers/cade05.pdf)
- [RTA open problem #24](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/24.html)
