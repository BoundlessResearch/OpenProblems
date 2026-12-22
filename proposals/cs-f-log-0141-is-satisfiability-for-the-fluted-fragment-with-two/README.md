# Is satisfiability for the fluted fragment with two transitive relations (no equality) decidable?

## Question

The fluted fragment $\mathcal{FL}$ restricts first-order logic so that every atomic formula applies to a contiguous suffix of the quantified variable sequence. Consider $\mathcal{FL}$ over a purely relational signature with no equality and two distinguished binary relations $t_1, t_2$ required to be transitive. Is the general satisfiability problem for this fragment decidable? (The companion Lean 4 statement formalizes general satisfiability over arbitrary non-empty structures.)

## Known

Ian Pratt-Hartmann and Lidia Tendera ("The Fluted Fragment with Transitivity", MFCS 2019, doi:10.4230/LIPIcs.MFCS.2019.18; arXiv:1906.09131) and its journal extension ("The Fluted Fragment with Transitive Relations", *Annals of Pure and Applied Logic* 173(1):103042, 2022, doi:10.1016/j.apal.2021.103042; arXiv:2006.11169) establish the sharp boundary around two transitive relations. In the MFCS 2019 paper (arXiv:1906.09131), they write verbatim: *"The status of the decidability of FL with just two transitive relations remains open."*

With a single transitive relation, $\mathcal{FL}$ has the finite model property and satisfiability is decidable; with three or more transitive relations (already in the two-variable fluted fragment $\mathcal{FL}^2$), or with two transitive relations plus equality (likewise already in $\mathcal{FL}^2$), satisfiability is undecidable. Subsequent work—including Pratt-Hartmann and Tendera on the fluted fragment with periodic counting / extensions (CSL 2023, doi:10.4230/LIPIcs.CSL.2023.32), recent decidability/complexity results on fluted and adjacent fragments (LIPIcs.CSL.2025.9; CEUR Vol-4091 paper08; arXiv:2612.14839v1)—does not settle equality-free $\mathcal{FL}$ with two transitive relations, which remains open as of December 2026.

## Sources

- [The Fluted Fragment with Transitivity (MFCS 2019, arXiv:1906.09131)](https://arxiv.org/abs/1906.09131)
- [MFCS 2019 Proceedings (doi:10.4230/LIPIcs.MFCS.2019.18)](https://doi.org/10.4230/LIPIcs.MFCS.2019.18)
- [The Fluted Fragment with Transitive Relations (APAL 2022, arXiv:2006.11169)](https://arxiv.org/abs/2006.11169)
- [APAL 173(1):103042, 2022 (doi:10.1016/j.apal.2021.103042)](https://doi.org/10.1016/j.apal.2021.103042)
- [Pratt-Hartmann & Tendera, CSL 2023 (doi:10.4230/LIPIcs.CSL.2023.32)](https://doi.org/10.4230/LIPIcs.CSL.2023.32)
