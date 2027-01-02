# Polynomial-Time Exact Optimal Dependence-Preserving Affine Tiling and Scheduling for Parametric Polyhedral Loop Nests

## Question

Resolve the open problem **Polynomial-Time Exact Optimal Dependence-Preserving Affine Tiling and Scheduling for Parametric Polyhedral Loop Nests** in Compilers and Formal Verification — End-to-End Verified Polyhedral Compilation. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch754D4D6.Domain4.SE2187_OptimalDependencePreservingPolyhedralSchedule` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2187` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Xuyang Li, Minghai Lu, Siyu Chen, Jiahao Xia, Annabelle Sujun Tang, Weiyi Chen, Jingbo Wang (2026-12-04), arXiv:2612.08368v1 [cs.PL], End-to-End Verified Polyhedral Compilation (https://arxiv.org/abs/2612.08368) in Compilers and Formal Verification — End-to-End Verified Polyhedral Compilation.

Background from the primary source abstract: Polyhedral compilation optimizes affine loop nests for data locality and parallelism. It represents a loop nest as a polyhedral program whose affine constraints describe instruction instances and their dependences. This representation provides a uniform way to compose loop transformations that are difficult to express directly on loop trees. Ensuring that these transformations preserve program semantics remains challenging. Prior work has verified affine scheduling and loop code generation in isolation, leaving essential transformations such as tiling outside the scope of those guarantees. We present PolCert, the first end-to-end verified pol

Verbatim excerpt from the primary source abstract: "The source code is available at this https URL ."

## Sources

- [End-to-End Verified Polyhedral Compilation (arXiv:2612.08368)](https://arxiv.org/abs/2612.08368)
