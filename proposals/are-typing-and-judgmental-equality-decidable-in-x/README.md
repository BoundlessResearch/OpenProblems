# Are Typing and Judgmental Equality Decidable in XTT (Cubical Type Theory with Boundary Separation and Regularity)?

## Question

**XTT** (Sterling, Angiuli, and Gratzer, FSCD 2019 & LMCS 2022) is a Cartesian cubical reconstruction of Observational Type Theory (a cubical language for Bishop sets) extending Martin-Löf's intensional type theory with dimension contexts and constraints $\Psi$, cubical path/equality types, generalized coercion (`coe`) satisfying *regularity* (transport along a constant type family is judgmentally the identity), *boundary separation* (yielding judgmental Uniqueness of Identity Proofs, UIP, as well as function extensionality), and cumulative closed universes $\mathcal{U}_k$ equipped with intensional type-case (`tycase`).

Does XTT enjoy normalization for open terms and decidable judgmental equality and typechecking?

> "We contribute XTT, a cubical reconstruction of Observational Type Theory [7] which extends Martin-Löf's intensional type theory with a dependent equality type that enjoys function extensionality and a judgmental version of the unicity of identity proofs principle (UIP): any two elements of the same equality type are judgmentally equal. Moreover, we conjecture that the typing relation can be decided in a practical way."
> — Jonathan Sterling, Carlo Angiuli, and Daniel Gratzer, *Cubical Syntax for Reflection-Free Extensional Equality* (FSCD 2019, LIPIcs 131:31, `arXiv:1904.08562v2`, Abstract).

*(Staged prose-only: faithfully encoding the full judgmental system of XTT — including dimension contexts, boundary separation, regularity for `coe`/`hcom`, and closed universes with `tycase` — requires a multi-thousand-line dependent-type-theory mechanization well outside a self-contained single-file Mathlib statement.)*

## Known

- Sterling, Angiuli, and Gratzer proved **canonicity** for closed terms of boolean type in XTT via cubical categorical gluing (FSCD 2019, `arXiv:1904.08562v2`) and extended the language and Artin-gluing canonicity proof to Bishop sets (*Logical Methods in Computer Science* 18(1), 2022, `arXiv:2003.01491`).
- Sterling and Angiuli (LICS 2021, `arXiv:2101.11479`) later proved normalization and decidability of judgmental equality for *univalent* Cartesian cubical type theory (without regularity or boundary separation) via synthetic Tait computability.
- However, extending normalization and decidable typechecking to XTT itself — where *regularity* and *boundary separation* (judgmental UIP) interact with open coercion and closed universes — remains open (reconfirmed on nLab, *XTT*, revised May 16, 2025: *"It is an open question if it additionally has decidable type checking and normalization"*).

## Sources

- Jonathan Sterling, Carlo Angiuli, and Daniel Gratzer, *Cubical Syntax for Reflection-Free Extensional Equality*, 4th International Conference on Formal Structures for Computation and Deduction (FSCD 2019), LIPIcs 131:31:1–31:25, `arXiv:1904.08562v2` [cs.LO], https://arxiv.org/abs/1904.08562.
- Jonathan Sterling, Carlo Angiuli, and Daniel Gratzer, *A Cubical Language for Bishop Sets*, *Logical Methods in Computer Science* 18(1), 2022, `arXiv:2003.01491` [cs.LO], https://arxiv.org/abs/2003.01491.
- nLab contributors, *XTT*, https://ncatlab.org/nlab/show/XTT (revised May 16, 2025).
