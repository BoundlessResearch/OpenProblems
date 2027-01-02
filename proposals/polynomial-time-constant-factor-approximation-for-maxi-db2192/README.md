# Polynomial-Time Constant-Factor Approximation for Maximum Example-Guided Conjunctive Query Synthesis Under Hard Constraints

## Question

Resolve the open problem **Polynomial-Time Constant-Factor Approximation for Maximum Example-Guided Conjunctive Query Synthesis Under Hard Constraints** in Databases and Query Synthesis — Example-Guided Conjunctive Query Synthesis. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch757D4D6.Domain5.DB2192_MaxEGSCQSynthesisConstApprox` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2192` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Satpreet Makhija (2026-12-31), arXiv:2612.50075v1 [cs.PL], Maximum Synthesis of Conjunctive Queries by Example-Guided Branch and Bound (https://arxiv.org/abs/2612.50075) in Databases and Query Synthesis — Example-Guided Conjunctive Query Synthesis.

Background from the primary source abstract: Example-guided synthesis (EGS) finds a relational query that derives every positive example and no negative one. A single wrong label can make that impossible, and the search then ends without a query. We extend EGS, for single conjunctive queries, to the maximum synthesis problem: given hard constraints and a set of soft examples, return a query that meets every hard constraint and satisfies as many soft examples as possible. The extension, MaxEGS, replaces the priority function and the first-solution stopping rule of EGS with a branch and bound. Adding an atom to a conjunctive query can only shrink its output, so the number of soft examples that a partial query derives bounds the score of every query below it. MaxEGS returns a query of maximum score in its bounded search space, and it needs no error threshold from the user. On 156 instances, 150 of them built from EGS benchmark targets, an OCaml prototype solves 147 within 8 seconds. A threshold-relaxation baseline solves 85, and subset enumeration solves 82 of the 146 it attempts. On 75 targets with clean labels, the solver time of MaxEGS is a median 10.3x lower than that of EGS.

Verbatim excerpt from the primary source abstract: "On 75 targets with clean labels, the solver time of MaxEGS is a median 10.3x lower than that of EGS."

## Sources

- [Maximum Synthesis of Conjunctive Queries by Example-Guided Branch and Bound (arXiv:2612.50075)](https://arxiv.org/abs/2612.50075)
