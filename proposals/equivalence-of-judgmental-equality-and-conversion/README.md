# Equivalence of Judgmental Equality and Conversion-Based Definitional Equality in Type Systems with Cumulativity

## Question

Consider dependent type theories with **cumulativity**—and specifically the Predicative Calculus of Cumulative Inductive Constructions ($\mathrm{pCuIC}$) underlying Coq/Rocq, which combines a predicative universe hierarchy ($\mathrm{Type}_i \preceq \mathrm{Type}_j$ for $i \le j$), contravariant/covariant subtyping rules under $\Pi$ and cumulative inductive types, and definitional conversion.

Is the **typed judgmental equality** presentation (defining $\Gamma \vdash t \simeq t' : A$ mutually with typing $\Gamma \vdash t : A$, as used for set-theoretic and categorical semantics) equivalent to the **untyped conversion-based** definitional equality / cumulativity presentation (as implemented in Coq's kernel and specified in PCUIC)? In particular, can the Siles--Herbelin (2012) equivalence theorem for Pure Type Systems be extended and proved for a type system with universe and inductive cumulativity?

## Known

From the source abstract (arXiv:2607.11329):

> "Universes are central to dependent type theory, and they are notoriously difficult to handle in a way that is both correct and usable."


- **Non-cumulative Pure Type Systems (Adams 2006; Siles and Herbelin 2012):** Adams (*J. Funct. Program.* 2006) and Siles and Herbelin (*J. Funct. Program.* 2012) proved that untyped conversion is always typable—establishing equivalence between typed judgmental equality and untyped conversion—for functional Pure Type Systems *without* cumulativity (and without $\eta$-conversion or inductive types).
- **Cumulative inductive types and MetaCoq/MetaRocq (Timany and Sozeau, FSCD 2018; Sozeau et al., JACM 2025):** Timany and Sozeau (FSCD 2018, Section 2, p. 29:5) introduced $\mathrm{pCuIC}$ with typed judgmental equality and noted that showing equivalence with Coq's conversion-based definitional equality in the presence of cumulativity remains open. The MetaCoq/MetaRocq verification program (`Coq Coq Correct!`, POPL 2020; Lennon-Bertrand, ITP 2021, `arXiv:2102.06513v2`; Sozeau et al., *JACM* Jan. 2025, `hal-04077552v3`) specifies and certifies PCUIC type checking using *untyped* conversion and *untyped* cumulativity throughout, explicitly remarking (`hal-04077552v3`, Section 2/3) that equivalence with typed-equality presentations such as Lee and Werner (LMCS 2011) remains unproved in MetaRocq (reiterated by Carneiro et al., `arXiv:2607.13662v2`, Dec. 2026).
- **2026 typed-conversion and cumulative-universe advances:** Felicissimo and Winterhalter (ICFP 2026, `hal-05520710v1`) scale typed confluence and algorithmic conversion checking to dependent type theories with $\Pi$ (without $\eta$), $\mathrm{Nat}$, $\Sigma$, proof-irrelevant `SProp`, observational equality / strong `J`, and *explicit* Agda-style `Lift` types, but do not handle Coq-style implicit subtyping cumulativity ($\preceq$) or cumulative inductive types. Coquand and Sterbac (TYPES 2026) and Sterbac and Sterling (POPL 2027, `arXiv:2607.11329v5`) prove equivalence between *typed* Tarski and *typed* Russell cumulative hierarchies (and judgmental smallness), rather than relating typed judgmental equality to Coq's untyped conversion relation.
- **Lean 4 formalization note:** Staged prose-only; the supplied `Domain4_SoftwarePL.lean` (`CumulativeTypeSystem`, `se1118_cumulativity_judgmental_conversion_equiv_open`) imposes no typing/conversion axioms on `judgEq` or `conv`, so instantiating `judgEq := (=)` and `conv := fun _ _ => True` makes the formalized statement provably false.

## Sources

- Amin Timany and Matthieu Sozeau, *Cumulative Inductive Types In Coq*, 3rd International Conference on Formal Structures for Computation and Deduction (FSCD 2018), LIPIcs Vol. 108, Article 29, pp. 29:1--29:16, DOI [`10.4230/LIPIcs.FSCD.2018.29`](https://doi.org/10.4230/LIPIcs.FSCD.2018.29), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol108-fscd2018/LIPIcs.FSCD.2018.29/LIPIcs.FSCD.2018.29.pdf).
- Vincent Siles and Hugo Herbelin, *Pure type system conversion is always typable*, *Journal of Functional Programming* 22(2) (2012), pp. 153--180, DOI [`10.1017/S0956796812000044`](https://doi.org/10.1017/S0956796812000044).
- Matthieu Sozeau, Yannick Forster, Meven Lennon-Bertrand, Jakob Nielsen, Nicolas Tabareau, and Théo Winterhalter, *Correct and Complete Type Checking and Certified Erasure for Coq, in Coq*, *Journal of the ACM* 72(1) (Jan. 2025), DOI `10.1145/3706056`, [HAL `hal-04077552`](https://hal.science/hal-04077552).
- Thiago Felicissimo and Théo Winterhalter, *Confluence Techniques for Dependent Type Theory with Typed Conversion*, ICFP 2026, [HAL `hal-05520710`](https://hal.science/hal-05520710).
- Raphaël Sterbac and Jonathan Sterling, *Fuss-Free Cumulative Universes: Theory and Practice*, *Proc. ACM Program. Lang.* 11, POPL (2027), Article 80, [`arXiv:2607.11329v5`](https://arxiv.org/abs/2607.11329).
