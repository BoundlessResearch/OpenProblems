# Initiality of the Syntactic Term Model in Cubical Categories with Families

## Question

Coquand, Huber, and Sattler (`LIPIcs.FSCD.2019.11` / `LMCS 18(1), 2022`, `arXiv:1902.06572v6`) formalize algebraic models of cubical type theory relative to a base category $\mathcal{C}$, an interval presheaf $I$, and an object of cofibrant propositions $F$ as **cubical categories with families (cubical CwFs)**: structured CwFs (with $\Pi$-types, $\Sigma$-types, cumulative universes $U_n$, and natural numbers $\mathbb{N}$) internal to presheaves over $\mathcal{C}$, extended with filling $\mathrm{fill}$, dependent path types $\mathrm{Path}$, and $\mathrm{Glue}$ types.

In Section 2.1 and Appendix A, they construct a stage-indexed formal type system whose judgmental equivalence classes form a **syntactic term model** $\mathcal{T}$ that is a cubical CwF. Is $\mathcal{T}$ initial in the category of cubical CwFs with strict morphisms (for fixed parameters $\mathcal{C}, I, F$)?

**Open Problem (`LIPIcs.FSCD.2019.11`, Appendix A; also Section 2.1 Conjecture 2):** *"We conjecture that we can follow a similar argument as in [29] to show that $\mathcal{T}$ is the initial cubical cwf."*

## Known

- Streicher (`[29]` / `[Str91]`, 1991) proved initiality of the syntactic term model for Martin-Löf type theory (Calculus of Constructions / contextual categories) by defining a partial interpretation relation inductively on raw annotated syntax and proving totality/uniqueness on derivable judgments.
- Coquand, Huber, and Sattler proved **homotopy canonicity** directly on the abstract initial cubical CwF $\mathcal{I}$ via Artin glueing (sconing), leaving the explicit identification $\mathcal{I} \cong \mathcal{T}$ via a partial interpretation proof in Appendix A as Conjecture 2 (`LIPIcs.FSCD.2019.11`, Section 2.1).
- Subsequent work by Uemura (`arXiv:1904.04097v3`) establishes *bi-initiality* up to equivalence in the general framework of representable map categories, rather than strict initiality of the stage-indexed syntactic term model $\mathcal{T}$ in the category of cubical CwFs.

In the primary source ([arXiv:1902.06572](https://arxiv.org/abs/1902.06572)), the authors state verbatim: "Cubical type theory provides a constructive justification of homotopy type theory."

## Sources

- Thierry Coquand, Simon Huber, and Christian Sattler, "Homotopy Canonicity for Cubical Type Theory", *4th International Conference on Formal Structures for Computation and Deduction (FSCD 2019)*, LIPIcs Vol. 131, pp. 11:1–11:23, [doi:10.4230/LIPIcs.FSCD.2019.11](https://doi.org/10.4230/LIPIcs.FSCD.2019.11); extended journal version *Logical Methods in Computer Science*, Vol. 18(1), 2022, [arXiv:1902.06572v6](https://arxiv.org/abs/1902.06572), Section 2.1 (Conjecture 2) and Appendix A.
