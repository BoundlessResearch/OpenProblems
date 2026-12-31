# Defining the Type of (∞, 1)-Categories Internally in Plain Homotopy Type Theory

## Question

Work in **plain homotopy type theory (HoTT)**—that is, intensional Martin-Löf type theory extended with univalence and higher inductive types, without two-level type theory, strict equality, or simplicial/directed extension layers.

Can one define a type of $(\infty, 1)$-categories internally in plain HoTT, with its functor types and internal coherence structure matching the intended $(\infty, 1)$-categorical semantics in arbitrary $\infty$-toposes (so that, for instance, given a pair of lex, accessible modalities $m, n$ in Uemura's mode-sketch framework, one can state internally to plain HoTT that the canonical map $\sharp_m^n : \mathcal{U}_n \to \mathcal{U}_m$ is a functor of $(\infty, 1)$-categories)?

## Known

From the source abstract (arXiv:2212.02444):

> "We show that certain diagrams of $\infty$-logoses are reconstructed in homotopy type theory extended with some lex, accessible modalities, which enables us to use plain homotopy type theory to reason about not only a single $\infty$-logos but also a diagram of $\infty$-logoses."


- **External functoriality for lex, accessible modalities (Uemura, FSCD 2023, Remark 22; LMCS 2026, Remark 3.2):** Given lex, accessible modalities $m$ and $n$ in plain HoTT, one can construct the action on morphisms $\prod_{A, B : \mathcal{U}_n} (A \to B) \to (\sharp_m^n A \to \sharp_m^n B)$ and verify any finite instance of the functorial coherence laws externally, while expressing that $\sharp_m^n$ is a functor internally remains blocked because no internal definition of $(\infty, 1)$-categories in plain HoTT is known. The March 2026 journal version (*Logical Methods in Computer Science* 22(1), Paper 25, `arXiv:2212.02444v6`, Remark 3.2) repeats this exact open problem unchanged.
- **Two-level and simplicial extensions vs. plain HoTT:** Riehl and Shulman (`arXiv:1705.07442`) and Weinberger (`arXiv:2202.13132`, `arXiv:2204.00938`, `arXiv:2205.00386`) develop synthetic $(\infty, 1)$-category theory via Segal and Rezk types inside *simplicial* HoTT—adding an extra strict shape layer (cubes/simplices and extension types) on top of HoTT rather than working in plain HoTT. Separately, Petrowitsch (`arXiv:2612.10708v1`, Dec. 2026) proves the Kapulkin--Lumsdaine internal-language correspondence between plain HoTT and elementary $\infty$-toposes, which concerns external semantics rather than an internal type of $(\infty, 1)$-categories.
- **Related HoTT open problem:** Defining uniform internal semisimplicial types (`SST : Nat -> Type_1`) in ordinary HoTT (`CS-D-LANG-0020`) is a closely related prerequisite blockage toward simplicial/Segal models internally in plain HoTT, whereas defining the full type of $(\infty, 1)$-categories internally in plain HoTT asks for the full $(\infty, 1)$-categorical structure (via simplicial or non-simplicial presentations).
- **Lean 4 formalization note:** Staged prose-only; formalizing intensional HoTT metatheory and internal $(\infty, 1)$-category semantics requires deep dedicated type-theoretic infrastructure, and the supplied the mathematical statement (`PlainHoTTSystem`, `se1116_hott_internal_infty1_categories_open`) leaves `defEq` and `coherentAtDim` unconstrained, making the mathematical formulation provably false by taking `defEq := fun _ _ _ _ => True`.

## Sources

- Taichi Uemura, *Homotopy Type Theory as Internal Languages of Diagrams of $\infty$-Logoses*, 8th International Conference on Formal Structures for Computation and Deduction (FSCD 2023), LIPIcs Vol. 260, Article 5, pp. 5:1--5:19, DOI [`10.4230/LIPIcs.FSCD.2023.5`](https://doi.org/10.4230/LIPIcs.FSCD.2023.5), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol260-fscd2023/LIPIcs.FSCD.2023.5/LIPIcs.FSCD.2023.5.pdf).
- Taichi Uemura, *Homotopy type theory as a language for diagrams of $\infty$-logoses*, *Logical Methods in Computer Science* 22(1) (Mar. 12, 2026), Paper 25, pp. 25:1--25:39, DOI `10.46298/LMCS-22(1:25)2026`, [`arXiv:2212.02444v6`](https://arxiv.org/abs/2212.02444).
- Emily Riehl and Michael Shulman, *A type theory for synthetic $\infty$-categories*, *Higher Structures* 1(1) (2017), pp. 147--224, [`arXiv:1705.07442`](https://arxiv.org/abs/1705.07442).
- Maximilian Petrowitsch, *Homotopy Type Theory as the Internal Language of Elementary $\infty$-Toposes*, [`arXiv:2612.10708v1`](https://arxiv.org/abs/2612.10708) (Dec. 2026).
