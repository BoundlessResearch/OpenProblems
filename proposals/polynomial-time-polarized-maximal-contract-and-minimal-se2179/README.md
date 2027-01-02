# Polynomial-Time Polarized Maximal-Contract and Minimal-Invariant Horn Solution Existence Over Finite-Domain Refinement Constraints

## Question

Resolve the open problem **Polynomial-Time Polarized Maximal-Contract and Minimal-Invariant Horn Solution Existence Over Finite-Domain Refinement Constraints** in Programming Languages — Refinement Types and Polarized Contract Synthesis. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch750D4D6.Domain4.SE2179_PolarizedHornContractMaxMinPolyTime` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2179` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Cole Kurashige, Nico Lehmann, Ranjit Jhala (2026-12-22), arXiv:2612.36265v1 [cs.PL] (OOPSLA 2027), Polarized Contract Synthesis (https://arxiv.org/abs/2612.36265) in Programming Languages — Refinement Types and Polarized Contract Synthesis.

Background from the primary source abstract: Modular contract annotations -- preconditions, postconditions, and loop invariants -- are needed for scalable code verification, but writing them is tedious and error-prone. Prior automated approaches, based on abduction, SyGuS, or sampling, are limited to integer-manipulating programs and cannot handle collections, closures, or generics, because they rely on quantifier elimination over the full verification condition. We introduce Wick, a method that overcomes these limitations using two insights. First, we use refinement typing to decompose reasoning about collections, closures, and polymorphism into simple quantifier-free Horn constraints,

Verbatim excerpt from the primary source abstract: "Further, we demonstrate that Wick lets frontier Language Models of varying sizes verify a 7 KLOC code base more reliably, while taking 13-30% less time and 50-70% less cost."

## Sources

- [Polarized Contract Synthesis (arXiv:2612.36265)](https://arxiv.org/abs/2612.36265)
