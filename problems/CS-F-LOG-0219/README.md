# Lower Bounds for First-Order Logic with Maltsev-Closed Arity-k Quantifiers and Unbounded Variables

## Question

In finite model theory and descriptive complexity, let $\mathrm{FO}(\mathbf{Q}^{\mathrm{Maltsev}}_k)$ denote first-order logic extended with all Lindström (generalized) quantifiers of arity at most $k$ that are closed under Maltsev partial polymorphisms (equivalently, arising from constraint satisfaction problems and algebraic closure conditions admitting a Maltsev operation $m(x, y, y) = x$ and $m(x, x, y) = y$).

**Open Problem (Dawar, Hella, and Pago, CSL 2026, Section 1):** Prove expressibility lower bounds for first-order logic with Maltsev-closed quantifiers of fixed arity $k$ when the number of variables is unbounded—in particular, exhibit an explicit polynomial-time decidable, isomorphism-invariant property of finite structures (or graphs) that is not definable in $\mathrm{FO}(\mathbf{Q}^{\mathrm{Maltsev}}_k)$ for any fixed $k$, or establish a strict arity hierarchy without bounding the number of variables.

## Known

From the source abstract (DOI:10.4230/LIPIcs.CSL.2026.9):

> "We investigate the expressive power of generalized quantifiers closed under partial polymorphism conditions motivated by the study of constraint satisfaction problems."


- **Bounded-variable separation:** Dawar, Hella, and Pago (CSL 2026, Theorem 37) establish a first lower bound when both the arity of the quantifiers and the number of variables are bounded by $k$, proving via an algebraic construction and a Maltsev-closed quantifier pebble game that Maltsev-closed quantifiers are strictly weaker than general arity-$k$ quantifiers in the $k$-variable fragment.
- **Limitation of CFI-like constructions:** As noted in Section 1 of Dawar, Hella, and Pago (CSL 2026), standard Cai–Fürer–Immerman (CFI) constructions are solvable by linear-algebraic / Maltsev-closed quantifiers, so proving lower bounds with unbounded variables requires a fundamentally different hard family of finite structures.
- **Status:** Open through December 2026. No formal Lean 4 statement is attached because faithful formalization of general arity-$k$ Lindström quantifiers closed under Maltsev partial polymorphisms over arbitrary finite relational structures exceeds lightweight standalone foundations.

## Sources

- Anuj Dawar, Lauri Hella, and Benedikt Pago, *Arity Hierarchies for Quantifiers Closed Under Partial Polymorphisms*, 34th EACSL Annual Conference on Computer Science Logic (CSL 2026), LIPIcs Vol. 363, Article 9, [`LIPIcs.CSL.2026.9`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol363-csl2026/LIPIcs.CSL.2026.9/LIPIcs.CSL.2026.9.pdf) (Section 1).
