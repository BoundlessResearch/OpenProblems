# Polynomial-Time Compositional Certification of Calibration and Scope Preservation Across Heterogeneous LLM Component Boundaries

## Question

Resolve the open problem **Polynomial-Time Compositional Certification of Calibration and Scope Preservation Across Heterogeneous LLM Component Boundaries** in Software Engineering and Formal Verification of Compound AI Systems. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch745D4D6.Domain4.SE2169_CompositionalUncertaintyPropagation` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2169` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Boming Xia, Liming Zhu, Erdun Gao, Qinghua Lu, Minhui Xue, Dino Sejdinovic (2026-04-26), arXiv:2604.23505v1 [cs.SE], Uncertainty Propagation in LLM-Based Systems (https://arxiv.org/abs/2604.23505) in Software Engineering and Formal Verification of Compound AI Systems.

Background from the primary source abstract: Uncertainty in large language model (LLM)-based systems is often studied at the level of a single model output, yet deployed LLM applications are compound systems in which uncertainty is transformed and reused across model internals, workflow stages, component boundaries, persistent state, and human or organisational processes. Without principled treatment of how uncertainty is carried and reused across these boundaries, early errors can propagate and compound in ways that are difficult to detect and govern. This paper develops a systems-level account of uncertainty propagation. It introduces a conceptual framing for characterising propagated uncertainty signals, presents a structured taxonomy spanning intra-model (P1), system-level (P2), and socio-technical (P3) propagation mechanisms, synthesises cross-cutting engineering insights, and identifies five open research challenges.

Verbatim excerpt from the primary source abstract: "It introduces a conceptual framing for characterising propagated uncertainty signals, presents a structured taxonomy spanning intra-model (P1), system-level (P2), and socio-technical (P3) propagation mechanisms, synthesises cross-cutting engineering insights, and identifies five open research challenges."

## Sources

- [Uncertainty Propagation in LLM-Based Systems (arXiv:2604.23505)](https://arxiv.org/abs/2604.23505)
