# Computational Complexity of Zeroness and Equivalence for Differential Tree Automata

## Question

What is the worst-case computational complexity of deciding whether the ordinary generating function (or formal tree series) of a $\mathbb{Q}$-differential tree automaton is identically zero — and, equivalently, deciding equality/equivalence of two $\mathbb{Q}$-differential tree automata (or differentially algebraic power series presented by multi-holonomic bilinear recurrences)?

In the full version of Ait El Manssour, Cheval, Shirmohammadi, and Worrell (*LICS 2026*, `arXiv:2407.08218`, Section 4.1 / `theorem2.tex`), after proving decidability of zeroness by reducing via an effective differential Nullstellensatz to Denef and Lipshitz's algorithm for formal power series solutions of ordinary differential polynomial systems, the authors note:

> "This procedure was recently implemented in~\cite{Boulier25}; however, we are not aware of an analysis of the complexity of this problem."

Next sentence:

> "This would be an interesting question for further research."

## Known

- **Expressiveness and decidability**: Differential tree automata generalize weighted tree automata by allowing transition weights to be rational functions $R(x) \in \mathbb{Q}(x)$ (without positive integer poles) evaluated at subtree sizes. Ait El Manssour, Cheval, Shirmohammadi, and Worrell (`LIPIcs.LICS.2026.70` / `arXiv:2407.08218`) prove that their ordinary generating functions coincide with the class of differentially algebraic power series, and obtain decidability of zeroness (Theorem 5) and automaton equivalence (Corollary 1 / Theorem 18) via Denef and Lipshitz's (1984) decision procedure for formal power series solutions of systems of ordinary differential polynomials.
- **Complexity status (2024–2026)**: For the strict subclass of constructibly differentiably algebraic (CDA / rationally dynamically algebraic) series — corresponding to commutative weighted basic parallel processes — Clemente (`CONCUR 2024`, `arXiv:2407.03638`) established a `2EXPSPACE` / `2EXPTIME` complexity upper bound using effective Hilbert Nullstellensatz techniques (noting that Boreale's earlier differential-bisimulation zeroness procedure likewise lacked a complexity analysis, as reiterated in `LIPIcs.LICS.2026.70` Section 1.4). For general differential tree automata and the Denef–Lipshitz procedure itself, the exact complexity remains unknown: Boulier, Lemaire, and Vu (`hal-05294349v4`, Oct 20, 2026, Section 1.2) state explicitly that *"The worst case complexity of Algorithm DenefLipshitz is unknown. It is at least equal to that of the differential elimination algorithm RosenfeldGroebner which is also unknown"*, even though upper bounds on the number of differentiations are known.
- **Scope note**: Unlike the provisional batch curation note that hypothesized an elementary upper bound, `arXiv:2407.08218` and `LIPIcs.LICS.2026.70` do not conjecture or mention elementary complexity; the open problem is to determine the computational complexity of this decision problem.

## Sources

- Rida Ait El Manssour, Vincent Cheval, Mahsa Shirmohammadi, and James Worrell, *"Differential Tree Automata"*, 41st Annual Symposium on Logic in Computer Science (LICS 2026), LIPIcs Vol. 380, Article 70, pp. 70:1–70:22. [DOI:10.4230/LIPIcs.LICS.2026.70](https://doi.org/10.4230/LIPIcs.LICS.2026.70)
- Full version: [arXiv:2407.08218](https://arxiv.org/abs/2407.08218) (Section 4.1 / `theorem2.tex`)
- François Boulier, François Lemaire, and Thi Xuân Vu, *"The DenefLipshitz Algorithm: Deciding the Existence of Formal Power Series Solutions in Differential Algebra"*, [hal-05294349v4](https://hal.science/hal-05294349v4) (Oct 20, 2026)
- Lorenzo Clemente, *"Multiplicity Equivalence of Basic Parallel Processes and Beyond"*, CONCUR 2024 / [arXiv:2407.03638](https://arxiv.org/abs/2407.03638) (2024)
