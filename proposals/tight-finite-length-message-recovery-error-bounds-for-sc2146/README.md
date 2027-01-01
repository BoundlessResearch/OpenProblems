# Tight Finite-Length Message-Recovery Error Bounds for Unbiased Optimal-Transport Multi-Bit LLM Watermarking Beyond the Union Bound

## Question

Multi-bit watermarking for large language models (LLMs) embeds a $k$-bit source identifier $m \in \{0, 1\}^k$ into generated token sequences of finite length $T$ while preserving the exact next-token distribution of the unwatermarked LLM (unbiasedness) and resisting text edits. In *UniCoMark* (arXiv:2612.48677, ICLR 2027), Zhao, Jia, and Wang co-design a fixed-length linear error-correcting code $\mathcal{C} \subseteq \{0, 1\}^n$ (of rate $R = k/n$ and minimum Hamming distance $d_{\min}$) with soft-information maximum-likelihood decoding and an optimal-transport (OT) unbiased sampling rule matched to the recovery objective.

In their theoretical recovery analysis, the authors bound the message-decoding failure probability using a union bound over all $2^k - 1$ competing codewords $c' \in \mathcal{C} \setminus \{c\}$. However, competing codewords overlap on many coordinates, so the same token-level noise events simultaneously favor multiple competitors; the naive union bound double-counts these overlapping error events and becomes loose in the practical short-text regime ($T \in [128, 512]$ tokens) and under moderate-to-high message payload $k$. As the authors explicitly state in Appendix G:
> "We leave this tighter finite-length analysis of message recovery to future work."

## Known

Multi-bit watermarking for large language models (LLMs) embeds a $k$-bit source identifier $m \in \{0, 1\}^k$ into generated token sequences of finite length $T$ while preserving the exact next-token distribution of the unwatermarked LLM (unbiasedness) and resisting text edits. In *UniCoMark* (arXiv:2612.48677, ICLR 2027), Zhao, Jia, and Wang co-design a fixed-length linear error-correcting code $\mathcal{C} \subseteq \{0, 1\}^n$ (of rate $R = k/n$ and minimum Hamming distance $d_{\min}$) with soft-information maximum-likelihood decoding and an optimal-transport (OT) unbiased sampling rule matched to the recovery objective.

In their theoretical recovery analysis, the authors bound the message-decoding failure probability using a union bound over all $2^k - 1$ competing codewords $c' \in \mathcal{C} \setminus \{c\}$. However, competing codewords overlap on many coordinates, so the same token-level noise events simultaneously favor multiple competitors; the naive union bound double-counts these overlapping error events and becomes loose in the practical short-text regime ($T \in [128, 512]$ tokens) and under moderate-to-high message payload $k$. As the authors explicitly state in Appendix G:
> "We leave this tighter finite-length analysis of message recovery to future work."

## Sources

- [UniCoMark: Unbiased and Robust Multi-bit LLM Watermarking via Co-design of Error-resilient Recovery and Sampling (arXiv:2612.48677)](https://arxiv.org/abs/2612.48677)
