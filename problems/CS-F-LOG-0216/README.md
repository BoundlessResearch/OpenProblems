# Existence of a Model of BTT Validating Internalization of the Modulus of Continuity Without Function Extensionality

## Question

In Baclofen Type Theory (BTT), a dependent type theory in which dependent elimination is restricted to be strict and function extensionality (`funext`) is not assumed, does there exist a consistent model validating the internal modulus-of-continuity principle (internalizing that every functional $F : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ has a modulus of continuity as a term inside the theory), or can a diagonalization paradox be constructed in BTT without `funext` to rule out such a model?

## Known

From the source abstract (DOI:10.4230/LIPIcs.CSL.2022.5):

> "We generalize to a rich dependent type theory a proof originally developed by Escardó that all System 𝚃 functionals are continuous."


- Escardó and Xu proved that in Martin-Löf Type Theory with function extensionality (`funext`), internalizing a uniform or pointwise modulus-of-continuity functional for $(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ yields a contradiction via a diagonalization argument.
- Baillon, Mahboubi, and Pédrot (CSL 2022) constructed a syntactic model of BTT into the Calculus of Inductive Constructions (CIC), showing that every closed BTT term of type $(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is externally continuous (the continuity rule).
- Because `funext` is independent of plain CIC, the Escardó–Xu diagonalization argument does not apply directly in BTT without `funext`, leaving open whether a BTT model can validate internal modulus of continuity or whether an alternative paradox exists.
- The authors conjectured that adding an extra presheaf layer allowing a varying number of fresh oracles in the context (analogous to modal exceptions for internalizing Markov's principle) might yield such a model, while subsequent sheaf-based work (Baillon, Mahboubi, and Pédrot, ESOP 2026) operates in a setting with function extensionality rather than settling the non-extensional BTT question.

## Sources

- Martin Baillon, Assia Mahboubi, and Pierre-Marie Pédrot, *Gardening with the Pythia: A Model of Continuity in a Dependent Setting*, CSL 2022, LIPIcs Vol. 216, Section 5.2 (p. 5:16): "However, in BTT it is unclear whether it is possible to construct a similar paradox, or if there exists a model of it which validates the internalization of the modulus of continuity." [https://drops.dagstuhl.de/storage/00lipics/lipics-vol216-csl2022/LIPIcs.CSL.2022.5/LIPIcs.CSL.2022.5.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol216-csl2022/LIPIcs.CSL.2022.5/LIPIcs.CSL.2022.5.pdf)
