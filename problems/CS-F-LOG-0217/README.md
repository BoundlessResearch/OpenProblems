# Computational Interpretation of Propositional Impredicativity Axioms for Univalent Foundations

## Question

Does there exist a computational interpretation (such as a type theory with a deterministic reduction semantics satisfying canonicity for closed natural-number terms) of Voevodsky's propositional impredicativity (propositional resizing) axioms together with the univalence axiom in univalent foundations?

## Known

From the source abstract (DOI:10.4230/LIPIcs.CSL.2021.28):

> "We develop domain theory in constructive univalent foundations without Voevodsky’s resizing axioms."


- Propositional resizing (asserting that every mere proposition in a universe $\mathcal{U}$ is equivalent to one in the lowest universe $\mathcal{U}_0$, or that the type $\Omega_{\mathcal{U}}$ of propositions in $\mathcal{U}$ is small) is a theorem under classical logic (excluded middle), since every proposition is equivalent to $\mathbf{0}$ or $\mathbf{1}$.
- In constructive univalent foundations, cubical type theories (such as CCHM and Cartesian cubical type theory) provide computational interpretations with canonicity for the univalence axiom and higher inductive types, but do not include propositional resizing.
- Uemura (2018, *Cubical Assemblies, a Univalent and Impredicative Universe and a Failure of Propositional Resizing*) showed that in the cubical assemblies model, a univalent and impredicative universe can exist while propositional resizing fails.
- Because of the lack of a known computational interpretation of propositional resizing, much of constructive univalent mathematics—including domain theory (de Jong and Escardó, CSL 2021)—is developed predicatively without resizing axioms.

## Sources

- Tom de Jong and Martín Hötzel Escardó, *Domain Theory in Constructive and Predicative Univalent Foundations*, CSL 2021, LIPIcs Vol. 183, Section 3 (p. 28:5): "The existence of a computational interpretation of propositional impredicativity axioms for univalent foundations is an open problem, however [45, 43]." [https://drops.dagstuhl.de/storage/00lipics/lipics-vol183-csl2021/LIPIcs.CSL.2021.28/LIPIcs.CSL.2021.28.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol183-csl2021/LIPIcs.CSL.2021.28/LIPIcs.CSL.2021.28.pdf)
