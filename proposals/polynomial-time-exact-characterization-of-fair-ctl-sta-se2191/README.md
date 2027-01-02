# Polynomial-Time Exact Characterization of Fair CTL-Star-Preserving State Merging in Explicit-State Model Checking

## Question

Resolve the open problem **Polynomial-Time Exact Characterization of Fair CTL-Star-Preserving State Merging in Explicit-State Model Checking** in Software Engineering and Model Checking — Fair CTL-Star State Merging. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch756D4D6.Domain4.SE2191_FairCTLStarStateMergingPolyTime` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2191` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Scott Moeller, Bhaskar Krishnamachari (2026-12-30), arXiv:2612.47874v1 [cs.SE], Stateright-TL: Expressive Temporal Model Checking of Real Software Across Programming Languages (https://arxiv.org/abs/2612.47874) in Software Engineering and Model Checking — Fair CTL-Star State Merging.

Background from the primary source abstract: Stateright-TL checks temporal properties of executable software components in finite, explicitly modeled environments. It extends Stateright with a common explicit-state engine for LTL, CTL and CTL* under weak and strong fairness. The Rust engine supports native models, and Stateright Frontends connects it to Go, C, C++, Java, Python and JavaScript/TypeScript components. The engine reuses state graphs across queries and produces replayable counterexamples. We give sufficient conditions for state merging to preserve fair CTL* properties. In a model of the Malachite consensus driver, a successor audit exposed 468 inconsistent pairs among 592,08

Verbatim excerpt from the primary source abstract: "Of these, 38 matched earlier reports, two matched later reports and 104 had no match in the searched corpus."

## Sources

- [Stateright-TL: Expressive Temporal Model Checking of Real Software Across Programming Languages (arXiv:2612.47874)](https://arxiv.org/abs/2612.47874)
