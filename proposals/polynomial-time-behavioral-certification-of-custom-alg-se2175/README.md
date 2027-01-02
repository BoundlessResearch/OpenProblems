# Polynomial-Time Behavioral Certification of Custom Algebraic Datatype Constructors and Eliminators in Verified Extraction

## Question

Resolve the open problem **Polynomial-Time Behavioral Certification of Custom Algebraic Datatype Constructors and Eliminators in Verified Extraction** in Programming Languages — Verified Extraction and Parametric Compilation. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch748D4D6.Domain4.SE2175_ParametricEliminatorRefinementCertifier` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2175` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Jeremy Thibault, Clement Pit-Claudel (2026-12-04), arXiv:2612.07505v1 [cs.PL], Verified Compilation Modulo Custom Type and Function Implementations (https://arxiv.org/abs/2612.07505) in Programming Languages — Verified Extraction and Parametric Compilation.

Background from the primary source abstract: In order to be run, programs verified in an interactive theorem prover are often extracted to an executable language. Existing verified extraction pipelines do not support custom extraction schemes that allow a user to customize the output of extraction, at least in part because their theorems pin the internal implementation of every type. To solve this, we propose building compilers that are parameterized by the implementation of the source types, i.e. constructors and eliminators. We characterize the correctness of such compilers behaviourally: a type is correctly implemented when its values and its eliminator respect a source reduction rule for pattern-matching. We apply our technique to two case studies: first, writing a compiler from a simple functional language to CompCert's Clight, and then, extending an existing verified extraction pipeline from Rocq to Malfunction.

Verbatim excerpt from the primary source abstract: "We apply our technique to two case studies: first, writing a compiler from a simple functional language to CompCert's Clight, and then, extending an existing verified extraction pipeline from Rocq to Malfunction."

## Sources

- [Verified Compilation Modulo Custom Type and Function Implementations (arXiv:2612.07505)](https://arxiv.org/abs/2612.07505)
