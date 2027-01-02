# Polynomial-Time Optimal Bounded-Budget Pre-Read Evidence-Set Selection Maximizing Induced-Bridge Completeness

## Question

Resolve the open problem **Polynomial-Time Optimal Bounded-Budget Pre-Read Evidence-Set Selection Maximizing Induced-Bridge Completeness** in Information Retrieval — Graph-Conditioned Evidence-Set Retrieval. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch754D4D6.Domain5.DB2186_OptimalBoundedBudgetEvidenceSetRetrieval` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2186` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Xingyu Chen, Shuming Zhang, Shuhan Zhang, GuangYu Wu, Yongxuan Lai (2026-12-06), arXiv:2612.09466v1 [cs.IR], WikiSetRisk: Bounded Graph-Conditioned Evidence-Set Retrieval for LLM-Compiled Wikis (https://arxiv.org/abs/2612.09466) in Information Retrieval — Graph-Conditioned Evidence-Set Retrieval.

Background from the primary source abstract: LLM-compiled Wikis turn source collections into linked pages that retrieval agents can navigate. Under a hard read budget, however, the agent must choose jointly sufficient pages before seeing their contents: one missing bridge can break multi-hop reasoning, while exposing graph structure on every query adds cost. This creates a pre-read action-allocation problem between never and always using the graph. To address this allocation problem, we present WikiSetRisk, a no-training controller that makes graph-conditioned retrieval a selective, bounded second-stage action. It first selects a joint evidence set from an anonymous page directory, then

Verbatim excerpt from the primary source abstract: "Together, these results establish one bounded graph-conditioned retrieval action as an effective and auditable strategy for complete evidence-set acquisition in the controlled pre-read layer of LLM-compiled Wikis."

## Sources

- [WikiSetRisk: Bounded Graph-Conditioned Evidence-Set Retrieval for LLM-Compiled Wikis (arXiv:2612.09466)](https://arxiv.org/abs/2612.09466)
