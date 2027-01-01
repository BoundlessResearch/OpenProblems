# Sound Effect-Polymorphic Tolerant Framing for Single-Pass Type-Safety Verification of Strict TypeScript

## Question

Consider a stratified kinded-world operational calculus with positive recursive types, invariant mutable arrays/records/maps, higher-order closures, exception edges, and tolerant-frame footprints checked by a modular single forward pass per SCC.
1. **Eliminating the Tolerant-Frame Bridge Hypothesis**: Prove that bounded effect-polymorphic tolerant framing with confined module state is sound directly over the full stratified kinded-world operational semantics (discharging the `effectKeptFactsSurvive` bridge hypothesis without ownership or linear types) so that every SCC accepted by the effect-polymorphic single pass satisfies `PassUnitSafe` across both normal and exceptional control-flow exits.
2. **Sharp Soundness Boundary**: If unrestricted bounded effect variables break tolerant-frame preservation in the presence of higher-order closure capture, mutable aliasing through recursive types, or re-entrant module-state callbacks, construct an explicit minimal well-typed counterexample program that passes the idealized effect-polymorphic rules yet violates a preserved heap fact at runtime, and characterize the minimal syntactic or confinement restriction on effect bounds sufficient to restore full operational soundness.

## Known

Standard strict TypeScript (`tsc --strict`) permits unsound behaviors including covariant mutable arrays, bivariant methods, unchecked assertions, and stale array-length bounds after mutation. In `arXiv:2612.39996v1`, Calcagno introduces TScert, a six-stage foundational verifier that decouples untrusted proposal synthesis (types, generic instantiations, call footprints, and loop-head invariants) from a single proved forward pass (`SinglePass`) operating per strongly connected component (SCC) of mutually recursive functions. The core mechanized theorem `unitAccepted_sound` (over 240 kLOC of Lean 4, zero unproved obligations, depending solely on Lean's standard logical foundations) establishes step-indexed Wright-Felleisen safety (`PassUnitSafe`) over an untyped JavaScript core calculus with stratified kinded worlds, positive recursive types, invariant mutable containers, and **tolerant frames** (relational change bounds over kinded heap regions without ownership types).

However, verifying real-world array-intensive libraries such as the 12-module Pretext text-layout codebase (266 units, 9,669 LOC) required an experimental **effect-polymorphic mode** introducing ten rules for bounded effect variables and confined module state so that higher-order callbacks and helper abstractions preserve array-bounds facts across calls without per-program escape hatches. In TScert v1.1.0, these ten effect-polymorphic rules are mechanized only in a standalone idealized heap model and bridged to the full operational single-pass checker via a single unproved bridge hypothesis (`effectKeptFactsSurvive`) kept strictly separate from `unitAccepted_sound`.

## Sources

- [TScert: Foundational Type-Safety Verification for Strict TypeScript (arXiv:2612.39996)](https://arxiv.org/abs/2612.39996)
