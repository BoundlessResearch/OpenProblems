# Optimal Joint Compression-Scheme Selection and Pipeline Scheduling under Asymmetric PCIe-to-HBM Bandwidth Disparities for GPU Data Movement

## Question

Consider a directed acyclic compute-and-transfer pipeline $G = (V, E)$ consisting of $n$ data chunks (tensors or columnar pages) $i \in \{1, \dots, n\}$ of uncompressed size $S_i > 0$ initially residing in host DRAM, to be transferred over a shared host-to-device interconnect of bandwidth $B_{\text{PCIe}} > 0$, decompressed on a GPU with memory bandwidth $B_{\text{HBM}} = \beta \cdot B_{\text{PCIe}}$ ($\beta > 1$) and $M$ parallel SMs, and consumed by downstream GPU kernels with compute demand $w_i > 0$.

Let $\mathcal{K} = \{c_0, c_1, \dots, c_m\}$ be a finite library of compression schemes (where $c_0$ is uncompressed pass-through). Applying scheme $c \in \mathcal{K}$ to chunk $i$ achieves compression ratio $\rho_i(c) \in (0, 1]$ (compressed byte size $\rho_i(c) S_i$), requires GPU decompression time $d_i(c, m_i) = \frac{S_i}{\theta_i(c, m_i)}$ when allocated $m_i \in \{1, \dots, M\}$ SMs, and consumes HBM bandwidth $b_i(c, m_i) \le B_{\text{HBM}}$.

A joint *compression-and-pipeline schedule* selects for each chunk $i$ a compression scheme $c_i \in \mathcal{K}$, an SM allocation $m_i \in \{1, \dots, M\}$, a PCIe transfer interval $[t_i^{\text{io}}, t_i^{\text{io}} + \rho_i(c_i) S_i / B_{\text{PCIe}}]$, a decompression interval $[t_i^{\text{dec}}, t_i^{\text{dec}} + d_i(c_i, m_i)]$ with $t_i^{\text{dec}} \ge t_i^{\text{io}} + \rho_i(c_i) S_i / B_{\text{PCIe}}$, and downstream kernel execution intervals respecting total SM capacity $M$ and aggregate HBM bandwidth $B_{\text{HBM}}$. The objective is to minimize end-to-end makespan $T_{\max}(\beta)$.

**Open Problem (AR1741):**
1. **Parametric Complexity and Approximation in $\beta$**: Characterize the exact computational complexity of minimizing makespan $T_{\max}(\beta)$ over joint compression-scheme choices $\{c_i\}$ and overlapped PCIe/SM/HBM schedules, and determine whether there exists a $(1 + \epsilon)$-approximation (PTAS) or tight constant-factor approximation whose runtime and guarantee scale cleanly across both PCIe-bound ($\beta \gg 1$) and HBM/SM-bound ($\beta \approx 1$) regimes.
2. **Online Input-Agnostic Scheme Selection**: When per-chunk compression ratios $\rho_i(c)$ are unknown until lightweight sampling on the host, determine the tight competitive ratio achievable by an online scheme selector against an offline oracle that knows $\{\rho_i(c)\}$ in advance as a function of the bandwidth disparity $\beta$.

## Known

Modern GPU analytics, graph processing, and LLM inference workloads are heavily bottlenecked by host-to-device PCIe interconnect bandwidth $B_{\text{PCIe}}$, which lags far behind on-package GPU high-bandwidth memory $B_{\text{HBM}}$ (often by $20\times$ to $60\times$). Yeo et al. (2026) introduce ZipFlow, a compiler-based framework that automatically generates and pipelines compressed data-movement and GPU-side parallel decompression kernels across modern GPUs.

While higher-ratio compression algorithms (e.g., ANS, Zstd, Bitpacking+Delta) sharply reduce PCIe transfer time, they consume more GPU Streaming Multiprocessor (SM) compute cycles and HBM bandwidth during decompression, potentially stalling downstream compute kernels. Yeo et al. observe that the exact balance between I/O savings and decompression latency depends critically on the PCIe-to-HBM bandwidth disparity ratio $\beta = B_{\text{HBM}} / B_{\text{PCIe}}$ and leave a principled analytical optimization of this tradeoff as open future work.

The exact verbatim quote appears in Yeo et al. (arXiv:2602.08190, 2026-02-09) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The paper provides a compiler framework and empirical profiling on fixed GPUs, leaving the analytical I/O-versus-decompression tradeoff under varying PCIe-to-HBM bandwidth disparities explicitly open.

Primary source open-problem statement: "It is also important to note that the tradeoff between I/O and decompression latencies is largely determined by the bandwidth disparity between PCIe and GPU memory, which represents an interesting direction for future work."

## Sources

- [ZipFlow: a Compiler-based Framework to Unleash Compressed Data Movement for Modern GPUs (arXiv:2602.08190)](https://arxiv.org/abs/2602.08190)
