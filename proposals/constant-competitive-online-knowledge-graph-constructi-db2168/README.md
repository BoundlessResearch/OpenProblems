# Constant-Competitive Online Knowledge-Graph Construction and Dynamic Pruning Under Combined Extraction, Storage, and Retrieval Token Cost

## Question

Resolve the open problem **Constant-Competitive Online Knowledge-Graph Construction and Dynamic Pruning Under Combined Extraction, Storage, and Retrieval Token Cost** in Information Retrieval and Online GraphRAG Systems. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch745D4D6.Domain5.DB2168_OnlineKnowledgeGraphCompetitiveCost` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2168` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Senem Isik, Nina Mishra, Supriya Nagesh, Amin Saberi, Tal Wagner (2026-12-19), arXiv:2612.31845v1 [cs.IR], PocketGraph: Just-in-Time Knowledge Graphs for Efficient RAG (https://arxiv.org/abs/2612.31845) in Information Retrieval and Online GraphRAG Systems.

Background from the primary source abstract: Graph retrieval-augmented generation (GraphRAG) has emerged as a powerful paradigm for equipping large language models with relational knowledge stored in graphs to support multi-hop reasoning. A central challenge is how to construct these knowledge graphs efficiently. Most methods build the graph upfront, before observing a single user query, incurring substantial costs to extract and store knowledge that subsequent queries may never use. We present PocketGraph, a lightweight GraphRAG method that requires no upfront graph construction and builds a lean graph on the fly, deciding when to build, use, and adapt it based on the query demand. To do so, a query router inspired by online caching, together with a simple rule that grows the graph around its most central entities, maintains a compact memory of highly reusable knowledge and controls the cumulative cost across graph construction, retrieval, and query answering. On query streams derived from diverse multi-hop question-answering benchmarks and real-world timestamped search logs, PocketGraph maintains competitive answer quality while storing at least 71% fewer relations than established graph construction methods and reduces total tokens for answering, retrieval, and online graph construction combined by up to 23% relative to standard RAG. Its savings grow as queries concentrate on recurring topics and adapt as user interests shift, enabling progressively more token-efficient GraphRAG over time with a small, slowly growing storage overhead.

Verbatim excerpt from the primary source abstract: "Its savings grow as queries concentrate on recurring topics and adapt as user interests shift, enabling progressively more token-efficient GraphRAG over time with a small, slowly growing storage overhead."

## Sources

- [PocketGraph: Just-in-Time Knowledge Graphs for Efficient RAG (arXiv:2612.31845)](https://arxiv.org/abs/2612.31845)
