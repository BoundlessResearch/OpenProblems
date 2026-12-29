# Strong Normalization of Higher-Order Mixed Set-Bag Queries with Nulls, Grouping/Aggregation, and Sorting

## Question

Can the strong normalization (and query-rewriting) theory for higher-order nested relational calculus with mixed set and bag semantics ($\mathrm{NRC}_\lambda(\mathrm{Set}, \mathrm{Bag})$) be extended to handle **null values, grouping/aggregation, and sorting simultaneously**, preserving termination of normalization to flat relational/SQL forms?

In the Conclusions of Ricciotti and Cheney (*FSCD 2020*, `LIPIcs.FSCD.2020.28` / *LMCS* 2022 `arXiv:2011.13451v9`, Section 8), after stating *"We are interested in extending our results for mixed set and bag semantics to handle nulls, grouping/aggregation, and sorting, thus extending higher-order language integrated query to cover all of the most widely-used SQL features"*, the authors write:

> "Normalization of higher-order queries in the presence of all of these features simultaneously remains an open problem, which we plan to consider next."

Immediate next sentence:

> "In addition, fully formalizing such normalization proofs also appears to be a nontrivial challenge."

## Known

- **Mixed set and bag higher-order queries (`LIPIcs.FSCD.2020.28` / `arXiv:2011.13451v9`)**: Ricciotti and Cheney develop a higher-order nested relational calculus $\mathrm{NRC}_\lambda(\mathrm{Set}, \mathrm{Bag})$ combining set and bag comprehensions, duplicate elimination ($\delta$), and promotion ($\iota$), and prove strong normalization via an adaptation of $\top\top$-lifting (biorthogonality / Girard-Tait reducibility candidates) despite commuting conversions across mixed collection constructors.
- **Partial follow-ups (2021–2026)**: In *"Comprehending nulls"* (`DBPL 2021`, `arXiv:2107.11347v1`), Ricciotti and Cheney extended higher-order language-integrated query normalization with SQL-style nulls and option types, while explicitly noting in Section 7 that combining nulls with heterogeneous set/bag semantics, higher-order queries, and grouping/aggregation remains open. No work through 2026 establishes strong normalization when higher-order functions, mixed set/bag semantics, nulls, grouping/aggregation, and sorting are all present simultaneously. (Note: the batch manifest omitted nulls and sorting, which are explicit components of the open problem in `arXiv:2011.13451v9`.)

## Sources

- Wilmer Ricciotti and James Cheney, *"Strongly Normalizing Higher-Order Relational Queries"*, 5th International Conference on Formal Structures for Computation and Deduction (FSCD 2020), LIPIcs Vol. 167, Article 28, pp. 28:1–28:22. [DOI:10.4230/LIPIcs.FSCD.2020.28](https://doi.org/10.4230/LIPIcs.FSCD.2020.28)
- Extended journal version: Logical Methods in Computer Science 18(3):23 (2022), [arXiv:2011.13451v9](https://arxiv.org/abs/2011.13451) (Conclusions, `paper.tex`)
- Related work: Wilmer Ricciotti and James Cheney, *"Comprehending nulls"*, DBPL 2021 / [arXiv:2107.11347v1](https://arxiv.org/abs/2107.11347) (Section 7)
