# Information-Theoretic Leakage Bounds and Recovery Complexity for Physical Electromagnetic Side-Channel Attacks on Parallel GPU LLM Inference

## Question

Consider autoregressive decoding of an LLM with hidden dimension $d$, vocabulary size $|V|$, and output projection (LM head) matrix $U \in \mathbb{R}^{|V| \times d}$ executed on a parallel GPU architecture with $W \ge 1$ concurrently executing warps/compute units. At decoding step $i$, given hidden state $h_i \in \mathbb{R}^d$, the GPU computes logits $z_i = U h_i$ and samples token $T_i \in V$.

Under a physical EM side-channel model with additive Gaussian measurement noise and concurrent warp superposition, the adversary observes a trace vector $Y_i \in \mathbb{R}^m$ given by
$$Y_i = \sum_{w=1}^{W} \mathcal{L}_w\bigl(U_{\mathcal{I}_w(i)}, h_i, \pi_w\bigr) + \eta_i, \qquad \eta_i \sim \mathcal{N}(0, \sigma^2 I_m),$$
where $\mathcal{I}_w(i) \subseteq V$ is the vocabulary tile scheduled on warp $w$, $\pi_w$ denotes randomized execution-order or masking randomness (if any countermeasure is active), and $\mathcal{L}_w$ is a bounded-energy physical leakage function (e.g., Hamming-weight or switching-activity emanation with per-warp signal energy $\le E_0$).

Let $\text{Adv}_{\mathcal{A}}(T_i \mid Y_i) = \Pr[\mathcal{A}(Y_i) = T_i] - \max_{v \in V} \Pr[T_i = v]$ denote the token-recovery advantage of an adversary $\mathcal{A}$ (with or without profiling access to the device), and let $I(T_i; Y_i)$ be the Shannon mutual information leaked per generated token.

**Open Problem (SC2172):**
1. **Parallel-Superposition Leakage Scaling**: Establish tight upper and lower bounds on the per-token mutual information $I(T_i; Y_i)$ and optimal profiling-adversary trace complexity $N_{\text{prof}}(\epsilon, W, \sigma^2, |V|)$ as a function of warp concurrency $W$, noise variance $\sigma^2$, and vocabulary size $|V|$ when the adversary exploits GPU-specific execution and tile-scheduling emanations.
2. **Minimum-Overhead Provable Countermeasures**: For execution-order randomization ($\pi_w$) and additive/multiplicative masking of the hidden state $h_i$ and LM head $U$, determine the minimum randomness entropy and computational latency overhead (as a function of $W$, $d$, and security parameter $\epsilon$) required to guarantee $I(T_i; Y_i) \le \epsilon$ against any physical EM adversary observing $q$ repeated queries.

## Known

Local edge deployment of Large Language Models (LLMs) is widely adopted to keep sensitive medical, financial, and personal prompts off cloud servers. Alhalawani et al. (2026) demonstrate that physical electromagnetic (EM) side-channel traces collected during CPU-based edge inference (LLaMA-3.2-1B-Instruct on a Raspberry Pi 5) leak both generated output tokens and user prompts, achieving $97.2\%$ classification accuracy across $50$ profiled sensitive keywords without software compromise.

However, production edge and workstation LLM deployments predominantly execute inference on parallel GPUs, where high clock frequencies, warp-level SIMT concurrency, and tensor-core matrix-vector superposition fundamentally alter the physical emanation signal-to-noise ratio (SNR) and temporal alignment. Alhalawani et al. explicitly identify extending physical EM token-recovery analysis and defenses to parallel GPU deployments as an open problem.

The exact verbatim quote appears in Section 8 (Discussion / Future Work) of Alhalawani et al. (arXiv:2610.14215, 2026-10-09) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The paper evaluates only sequential CPU-based edge inference and leaves GPU-based physical EM side-channel recovery and theoretical bounds explicitly open.

Primary source open-problem statement: "Future work may investigate adapting our methods to GPU-based deployments, for example, by exploiting GPU-specific execution and emanation patterns."

## Sources

- [Physical Side-Channel Attacks on Edge LLMs: Extracting Output Tokens and User Prompts (arXiv:2610.14215)](https://arxiv.org/abs/2610.14215)
