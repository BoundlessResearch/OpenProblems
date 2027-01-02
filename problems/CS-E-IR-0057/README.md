# Optimal Stopping and Sample-Complexity Bounds for Multimodal Visual-Reflection Loops in Multi-Round Agentic Document Retrieval

## Question

Motivated by Reflect and Retrieve (Gangopadhyay et al., arXiv:2612.27276v1, Oct 2026), which demonstrates on MMDocIR and ViDoRe V3 that an MLLM Reflection Agent visually inspecting retrieved page images to detect missing chart/table evidence and trigger targeted follow-up retrievals improves Recall@N from 0.628 to 0.663 on MMDocIR and 0.566 to 0.644 on ViDoRe V3 (contributing more gain than query decomposition once the base visual retriever is chosen), formalize multi-round visual-reflection retrieval as a budget-constrained active search problem. Given a corpus of $N$ visually rich document pages, a dense visual-text index with single-pass miss probability $\delta(q)$ on cross-modal queries, a noisy MLLM sufficiency-reflection oracle with false-sufficient rate $\alpha$ and false-insufficient rate $\beta$, and a per-round query-refinement operator with cost $c$, prove tight bounds on (i) the minimax expected number of retrieval rounds needed to attain target Recall@K $\ge 1 - \varepsilon$, and (ii) the exact calibration threshold in $(\alpha, \beta)$ below which adaptive visual reflection strictly dominates static one-shot query expansion under equal total token and retrieval budget.

## Known

Establishing principled stopping and calibration thresholds for multimodal agentic retrieval guides cost-effective scientific literature search over figure-, table-, and equation-heavy technical corpora.

## Sources

- [Reflect and Retrieve: Multimodal Agentic Retrieval with Reflection and Query Agents for Document Search (arXiv:2612.27276)](https://arxiv.org/abs/2612.27276)
