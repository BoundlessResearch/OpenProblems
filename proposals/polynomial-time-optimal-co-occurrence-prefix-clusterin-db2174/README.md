# Polynomial-Time Optimal Co-Occurrence Prefix Clustering Under Directional Re-Ranking Accuracy in Generative Recommendation

## Question

Resolve the open problem **Polynomial-Time Optimal Co-Occurrence Prefix Clustering Under Directional Re-Ranking Accuracy in Generative Recommendation** in Information Retrieval — Generative Recommendation and Semantic ID Factorization. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch748D4D6.Domain5.DB2174_FactorizedPrefixDirectionalRankingOpt` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2174` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Ahmad Bin Rabiah, Xiangyi Chen, Julian McAuley (2026-12-10), arXiv:2612.17611v1 [cs.IR; cs.LG], Factorizing Sequences for Generative Recommendation (https://arxiv.org/abs/2612.17611) in Information Retrieval — Generative Recommendation and Semantic ID Factorization.

Background from the primary source abstract: A user who buys a camp stove often buys a pot next, yet a typical generative recommender trained on such purchases can still recommend other stoves. The recommender fails because the semantic ID (SID) it generates for each item is fixed from that item's content before training, so items that could substitute for each other share an SID prefix. To change which items share a prefix, interaction sequences must shape the SID of the generated item, and even then a shared prefix is symmetric and cannot record which item comes next. We therefore introduce PAIR, which factorizes the sequence. Which items are used together shapes the SID, and which item comes next shapes the ranking. The tokenizer of PAIR, PairCode, gives items used together the same first token, learned from consecutive pairs counted in either order. PAIR then re-ranks the decoded candidates with the direction of those pairs. Because the first token pools evidence across the items that share it, older history items can be represented by their first token alone, which further improves accuracy. On three datasets, PAIR improves NDCG@10 by 5.0% to 15.1% over the strongest baseline, with the largest gains on rare items.

Verbatim excerpt from the primary source abstract: "On three datasets, PAIR improves NDCG@10 by 5.0% to 15.1% over the strongest baseline, with the largest gains on rare items."

## Sources

- [Factorizing Sequences for Generative Recommendation (arXiv:2612.17611)](https://arxiv.org/abs/2612.17611)
