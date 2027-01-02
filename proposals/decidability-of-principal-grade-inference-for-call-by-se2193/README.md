# Decidability of Principal Grade Inference for Call-by-Name Graded Monadic PCF with Bounded Lock-Order Effects

## Question

Resolve the open problem **Decidability of Principal Grade Inference for Call-by-Name Graded Monadic PCF with Bounded Lock-Order Effects** in Programming Languages and Type Systems — Flexibly Graded Effect Trees. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch757D4D6.Domain4.SE2193_GradedEffectTreePrincipalGradeDecidable` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2193` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Zachery Casey, Shin-ya Katsumata, Marco Gaboardi (2026-12-02), arXiv:2612.04709v1 [cs.PL], Grade Soundness from Flexibly Graded Effect Trees (https://arxiv.org/abs/2612.04709) in Programming Languages and Type Systems — Flexibly Graded Effect Trees.

Background from the primary source abstract: Graded monads attach a grade index to the monadic type of a computation to describe its computational effects. Grade soundness states that the grade of a computation bounds the computational effects it performs. We develop an operational approach to proving grade soundness in type theories with a graded monad. Our monadic small-step semantics runs a term to a tree of its executed operations. We grade the tree flexibly so that each leaf carries the grade of what remains to be run. The grade of the tree then bounds every trace through it followed by the grade of what remains at its end. We prove this bound once for any typed partially ordered monoid of grades. A type theory inherits the bound through a grade-preserving evaluation. When erasing the grades commutes with this evaluation, the bound also holds for the ungraded computation that actually runs. We instantiate the approach for a call-by-name graded monadic PCF with general recursion. It also yields effect soundness for a call-by-value type-and-effect system. Read as languages, grades contain every terminating trace. Typed grades can also enforce a lock order against deadlock or express Hoare triples. We mechanize our development in Lean 4.

Verbatim excerpt from the primary source abstract: "Typed grades can also enforce a lock order against deadlock or express Hoare triples."

## Sources

- [Grade Soundness from Flexibly Graded Effect Trees (arXiv:2612.04709)](https://arxiv.org/abs/2612.04709)
