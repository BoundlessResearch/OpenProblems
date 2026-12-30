# Decidability of Zero Isolation for Polynomially Ambiguous Weighted Automata Over Nonnegative Rationals

## Question
Given a polynomially ambiguous weighted automaton $\mathcal{A}$ over the semiring of nonnegative rationals $\mathbb{Q}_{\ge 0}(+, \cdot)$—meaning the number of accepting (nonzero-weight) runs on every word $w \in \Sigma^*$ is bounded by a polynomial in $|w|$—is the zero isolation problem decidable: does there exist $c \in \mathbb{Q}_{>0}$ such that $\mathcal{A}(w) \ge c$ for all $w \in \Sigma^*$?

## Known
For unrestricted (and even linearly ambiguous, for threshold problems) weighted automata over $\mathbb{Q}_{\ge 0}(+, \cdot)$, zero isolation is undecidable, whereas for finitely ambiguous weighted automata it is decidable assuming Schanuel's conjecture (Czerwiński, Lefaucheux, Mazowiecki, Purser, and Whiteland, LICS 2022, arXiv:2205.13516). The same paper proves boundedness is decidable in $\mathrm{PTIME}$ for copyless linear cost-register automata (CCRA) over $\mathbb{Q}_{\ge 0}$, proves zero isolation is undecidable for nonlinear copyless CRA, and proves decidability of zero isolation in 3-register simple linear CCRA assuming Schanuel's conjecture. Subsequent work (Jecker, Mazowiecki, and Purser, arXiv:2310.02204v2, 2025; Mazowiecki, Puch, and Smertnig, arXiv:2502.07356 / STACS 2026) studies determinisation, unambiguisation, and pumping properties for polynomially ambiguous weighted automata, leaving zero isolation open.

In the primary source ([arXiv:2205.13516](https://arxiv.org/abs/2205.13516)), the authors state verbatim: "Assuming Schanuel's conjecture is true, we prove decidability of universal coverability for three-dimensional OVAS, which implies decidability of zero isolation in a model with at most three independent registers."

## Sources
- Wojciech Czerwiński, Engel Lefaucheux, Filip Mazowiecki, David Purser, and Markus A. Whiteland, *The boundedness and zero isolation problems for weighted automata over nonnegative rationals*, LICS 2022 / arXiv:2205.13516v1 (`https://arxiv.org/abs/2205.13516`).
