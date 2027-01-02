# Polynomial-Time Sound and Complete Fixpoint Retention Verification for General Global Constraints in Constraint Programming

## Question

Resolve the open problem **Polynomial-Time Sound and Complete Fixpoint Retention Verification for General Global Constraints in Constraint Programming** in Formal Methods and Automated Reasoning — Constraint Programming Proof Certification. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch751D4D6.Domain4.SE2181_PolyTimeGlobalConstraintRetentionCheck` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2181` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Emir Demirovic, Maarten Flippo, Imko Marijnissen, Clement Pit-Claudel (2026-12-23), arXiv:2612.38733v1 [cs.LO; cs.AI; cs.PL], Sound and Complete Proof Certification of Constraint Programming Solvers (https://arxiv.org/abs/2612.38733) in Formal Methods and Automated Reasoning — Constraint Programming Proof Certification.

Background from the primary source abstract: Constraint programming (CP) solvers combine search with constraint propagation to solve combinatorial optimisation problems. An error in any component can lead a solver to incorrectly claim that a problem is infeasible or that a solution is optimal. Proof logging addresses this: the solver emits a proof of its claim, which a formally verified checker validates. However, existing verified checkers for combinatorial solvers are proved sound but not complete: the proofs they accept are defined by their code, so a rejection does not imply that a proof is incorrect. Completeness requires a formal specification of the proofs a checker must accept, 

Verbatim excerpt from the primary source abstract: "Our checker, croc, is the first for combinatorial solvers proved sound and complete; it supports almost all techniques of the state-of-the-art CP solvers Pumpkin and Huub, and the presolver PaPILO on general integer programs, and our retention checking reveals defects in four of Pumpkin's propagators that other verification approaches cannot detect."

## Sources

- [Sound and Complete Proof Certification of Constraint Programming Solvers (arXiv:2612.38733)](https://arxiv.org/abs/2612.38733)
