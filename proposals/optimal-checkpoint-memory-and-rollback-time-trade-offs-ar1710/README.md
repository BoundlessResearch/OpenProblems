# Optimal Checkpoint Memory and Rollback Time Trade-offs for Bit-Exact Speculative Decoding on Hybrid Recurrent-Attention Accelerators

## Question

Let $\mathbb{F}$ be a finite IEEE-754 floating-point format with a fixed deterministic row-invariant update operator
$$\Phi : \mathcal{S} \times \mathcal{X} \to \mathcal{S},$$
where $\mathcal{S} \subseteq \mathbb{F}^{S_r}$ is the recurrent state space of size $S_r$ words and $\mathcal{X}$ is the token input space. Given an initial committed state $s_0 \in \mathcal{S}$ and a verified draft sequence $(x_1, \dots, x_K) \in \mathcal{X}^K$, the canonical sequential state trajectory is defined by
$$s_t = \Phi(s_{t-1}, x_t) \quad \text{for } t = 1, \dots, K.$$

A **bit-exact rollback schedule** with HBM checkpoint budget $M \in \{1, \dots, K\}$ consists of:
1. A checkpoint placement map $C \subseteq \{0, 1, \dots, K\}$ with $|C| \le M$ and $0 \in C$, storing exact snapshots $\{s_c : c \in C\}$ during the forward verification pass; and
2. A deterministic recovery algorithm $\mathcal{R}$ that, upon observing any acceptance length $\alpha \in \{0, 1, \dots, K\}$ (or a draft-tree acceptance path $p \in \mathcal{T}$ of depth at most $K$), reconstructs $s_\alpha \in \mathcal{S}$ bit-for-bit identically to the sequential trajectory using only stored checkpoints and exact evaluations of $\Phi$ (or bit-exact associative block folds that preserve the exact IEEE-754 output $s_\alpha$).

Let $T_{\mathrm{wc}}(K, M)$ denote the worst-case number of sequential $\Phi$-steps required by $\mathcal{R}$ over all $\alpha \in \{0, \dots, K\}$, and let $T_{\mathrm{exp}}(K, M; \pi)$ denote the expected rollback steps under an acceptance-length distribution $\pi$ on $\{0, \dots, K\}$.

**Open Questions:**
1. **Worst-Case Space-Time Frontier under Non-Associative $\Phi$:** For an arbitrary non-invertible, non-associative IEEE-754 transition map $\Phi$ (modeling Gated DeltaNet updates with finite-precision rounding), determine the exact minimum worst-case rollback latency $T_{\mathrm{wc}}^*(K, M)$ achievable with $M$ checkpoints, and prove whether any sub-linear checkpoint budget $M = o(K)$ can achieve $T_{\mathrm{wc}}(K, M) = O(\log K)$ without relaxing bit-exactness to $\varepsilon$-approximate floating-point equivalence.
2. **Tree-Structured Speculative Rollback:** Extend the lower bound to speculative draft trees $\mathcal{T}$ of size $N$ and depth $D$, where an adversary chooses the accepted leaf path after checkpointing. Characterize the exact competitive ratio between static checkpoint placement and online HBM-bandwidth-aware checkpointing when checkpoint writes incur a non-zero memory latency $\lambda > 0$ relative to one $\Phi$-step.
3. **Distributional Optimality:** Given a known geometric acceptance law $\pi(\alpha) \propto q^\alpha$ (with token acceptance rate $q \in (0, 1)$), derive the closed-form optimal checkpoint set $C^*(K, M, q, \lambda)$ minimizing total expected step time (checkpoint write overhead plus expected rollback recomputation).

## Known

Lossless speculative decoding accelerates autoregressive LLM inference by verifying a draft block of $K$ candidate tokens in parallel and accepting the longest matching prefix of length $\alpha \in \{0, 1, \dots, K\}$. On pure Transformer decoders, rejecting the suffix of length $K - \alpha$ requires only truncating the KV cache pointer. However, hybrid recurrent-attention architectures (such as Gated DeltaNet hybrids and state-space-model/Transformer blends) maintain mutable recurrent state matrices $H_t \in \mathbb{F}^{d_k \times d_v}$ that are overwritten in place during parallel block verification.

In *GGUFLASH* (arXiv:2612.48743), Liu et al. achieve 100% token-identical speculative decoding on NVIDIA H100 GPUs (2.96--6.21x faster than plain `llama.cpp` and 1.29--1.88x faster than `llama.cpp` with native `DFlash(2)`) by combining load-time INT8 tensor-core weight repacking, row-invariant floating-point reductions, position-keyed sampling, and a tape-and-fold recurrent state rollback mechanism. Because floating-point addition and fused multiply-add in finite-precision arithmetic $\mathbb{F}$ are non-associative, naive algebraic inversion of recurrent updates or arbitrary parallel prefix trees break bit-exact equivalence with sequential token-by-token decoding. Storing a full recurrent state snapshot at every draft position costs $O(K \cdot S_r)$ high-bandwidth memory (HBM), which scales poorly for large draft trees or long speculative horizons $K$, whereas recomputing from the block start costs $O(K)$ sequential latency.

## Sources

- [GGUFlash: An Inference Engine for Fast, Lossless Speculative Decoding of Quantized GGUF LLMs (arXiv:2612.48743)](https://arxiv.org/abs/2612.48743)
