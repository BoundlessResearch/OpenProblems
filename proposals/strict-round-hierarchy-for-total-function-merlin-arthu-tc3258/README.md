# Strict Round Hierarchy for Total-Function Merlin-Arthur Communication Complexity

## Question

Resolve the open problem **Strict Round Hierarchy for Total-Function Merlin-Arthur Communication Complexity** in Interactive Communication Complexity — Merlin-Arthur Round Hierarchy. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch750D4D6.Domain6.TC3258_TotalFunctionMACCRoundHierarchy` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3258` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Zikuan Huang (2026-12-22), arXiv:2612.37884v1 [cs.CC; quant-ph], MA^cc Round Hierarchy Theorems (https://arxiv.org/abs/2612.37884) in Interactive Communication Complexity — Merlin-Arthur Round Hierarchy.

Background from the primary source abstract: We establish a strict round hierarchy for Merlin--Arthur communication complexity, resolving a question of Klauck and Podder for promise problems. For every fixed $r\geq 1$, we construct an explicit two-party promise problem of total input length $N$ that admits a public-coin randomized protocol with $r+1$ messages, $O_r(\log N)$ bits of communication, and perfect completeness. With only $r$ messages, even when Merlin sees both inputs and supplies both players with the same classical proof, the total cost of the proof and communication is $N^{\Omega_r(1)}$. Both bounds hold for either prescribed first sender. The lower bound continues to hold

Verbatim excerpt from the primary source abstract: "In particular, the same family of problems witnessing our round hierarchy admits efficient one-way classical verification when Merlin's proof is quantum."

## Sources

- [$\mathsf{MA}^{\mathrm{cc}}$ Round Hierarchy Theorems (arXiv:2612.37884)](https://arxiv.org/abs/2612.37884)
