# Polynomial-Time Minimum-Metadata Compaction Function Synthesis for Pure Operation-Based CRDTs

## Question

Resolve the open problem **Polynomial-Time Minimum-Metadata Compaction Function Synthesis for Pure Operation-Based CRDTs** in Programming Languages — Replicated Data Types and Program Synthesis. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch749D4D6.Domain4.SE2177_MinMetadataCRDTSynthesisPolyTime` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2177` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Dina Borrego, Jim Bauwens, Carlos Baquero, Nuno Preguica, Carla Ferreira, Elisa Gonzalez Boix (2026-12-28), arXiv:2612.44847v1 [cs.PL; cs.DC], Synthesizing Pure Operation-Based CRDTs (https://arxiv.org/abs/2612.44847) in Programming Languages — Replicated Data Types and Program Synthesis.

Background from the primary source abstract: Despite the widespread adoption of conflict-free replicated data types (CRDTs), designing new CRDTs remains challenging, requiring specialized expertise to ensure strong convergence while developing mechanisms, such as compaction functions, that prevent unbounded memory growth. Prior work on synthesizing replicated data types from sequential specifications either produces mixed-consistency designs that reintroduce synchronization to ensure convergence or preserve invariants, or targets state-based CRDTs without fully automating the search for designs. This paper presents a formal framework for synthesizing pure operation-based CRDTs, together with their compaction functions, from sequential specifications. Given the semantic properties of a sequential specification and an arbitration order over conflicting operations, the framework derives safe compaction functions that provably preserve strong convergence and sequential semantics. We implement the framework in Morpheus, a tool that enumerates all valid arbitration orders from a single specification, letting developers select from a portfolio of correct CRDT designs. Compared to the state of the art, Morpheus autonomously explores all valid conflict-resolution policies within seconds. Our evaluation shows that the synthesized designs avoid unbounded metadata growth, exhibiting metadata overhead comparable to, or in some cases lower than, manually optimized CRDTs (e.g., RWSet). All results are mechanically verified in Rocq.

Verbatim excerpt from the primary source abstract: "All results are mechanically verified in Rocq."

## Sources

- [Synthesizing Pure Operation-Based CRDTs (arXiv:2612.44847)](https://arxiv.org/abs/2612.44847)
