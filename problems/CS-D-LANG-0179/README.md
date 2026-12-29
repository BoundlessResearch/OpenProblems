# Algebraic Characterization of Regular Languages in UDynSigma1

## Question

In dynamic descriptive complexity, $\mathrm{UDyn}\Sigma_1$ denotes the class of languages maintainable by dynamic first-order programs that use only **unary** auxiliary relations and update formulas in $\Sigma_1$ (existential first-order formulas $\exists^* \varphi$, not restricted to be positive) under single-letter replacement updates.

Find a precise algebraic characterization—for instance via syntactic monoids, syntactic ordered monoids, or pseudovarieties—of the regular languages belonging to $\mathrm{UDyn}\Sigma_1$.

## Known

- Barloy, Tschirbs, Vortmeier, and Zeume (STACS 2026) established algebraic characterizations for several fragments of $\mathrm{DynFO}$ on regular languages, including quantifier-free and positive existential fragments with unary auxiliary relations.
- In Section 1 (p. 9:3) they explicitly state: *"We leave open the question to find a precise algebraic characterization of languages in $\mathrm{UDyn}\Sigma_1$, i.e., languages maintainable by (not necessarily positive) $\exists^*$-formulas and unary auxiliary relations. We discuss challenges towards answering this question in Section 6."*
- Allowing negation inside $\Sigma_1$ update formulas significantly increases expressive power over positive $\Sigma_1$ updates, creating algebraic obstacles analyzed in Section 6 of the paper that prevent a direct transfer of their characterizations for weaker fragments.

## Sources

- Corentin Barloy, Felix Tschirbs, Nils Vortmeier, and Thomas Zeume, *Algebraic Characterizations of Classes of Regular Languages in DynFO*, STACS 2026, LIPIcs Vol. 364, Article 9 ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/LIPIcs.STACS.2026.9/LIPIcs.STACS.2026.9.pdf)).
