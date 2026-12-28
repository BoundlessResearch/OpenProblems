# Is having few subpowers equivalent to admitting polynomial-length pp-definitions for finite constraint languages?

## Question

Let $\Gamma$ be a finite constraint language on a finite domain (a finite set of finitary relations). $\Gamma$ has few subpowers if the number of pairwise non-equivalent pp-definable $n$-ary relations is bounded by $2^{p(n)}$ for some polynomial $p$, and $\Gamma$ has polynomial-length pp-definitions if every pp-definable $n$-ary relation over $\Gamma$ admits a pp-formula of length at most $q(n)$ for some polynomial $q$. Is it true that, for every finite constraint language $\Gamma$, $\Gamma$ has few subpowers if and only if $\Gamma$ has polynomial-length pp-definitions?

## Known

Bulín and Kompatscher ("Polynomial definability in constraint languages with few subpowers", arXiv:2305.01984v3, Jan 2026; MFCS 2023, originally "Short definitions in constraint languages"; SIAM J. Discrete Math. 40(4), 1762–1784, 2026, DOI 10.1137/26M1844335) pose this as Conjecture 1.1. The direction "short pp-definitions imply few subpowers" is immediate by counting formulas; the converse is the open part. They verify the full equivalence for a large subclass, namely languages whose polymorphism algebra generates a residually finite variety, which includes all constraint languages on three-element domains (the Boolean case was known under the name polynomial closedness). If the conjecture holds it places the subpower membership problem for algebras with few subpowers in co-NP. The counting characterization of few subpowers used here is equivalent to the standard edge-term (Maltsev / few-subpowers) condition on the polymorphism clone. (Note: the header comment in the Lean file references a stale placeholder ID; the assigned catalog ID is CS-F-LOG-0177 / catalogKey B176ccf-SE819.) An arXiv search (December 2026) found no resolution.

## Sources

- [Polynomial definability in constraint languages with few subpowers](https://arxiv.org/abs/2305.01984)
- [Short definitions in constraint languages (MFCS 2023)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2023.28)
- [Polynomial definability in constraint languages with few subpowers (SIAM J. Discrete Math. 40(4), 2026)](https://doi.org/10.1137/26M1844335)
