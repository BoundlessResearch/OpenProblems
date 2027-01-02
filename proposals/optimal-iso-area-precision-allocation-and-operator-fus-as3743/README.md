# Optimal Iso-Area Precision Allocation and Operator-Fused Scheduling Bounds for Hybrid-Format NPU-PIM LLM Accelerators

## Question

Motivated by P3-LLM (Chen et al., ISCA 2026, arXiv:2511.06838v4), which co-designs an integrated NPU and DRAM processing-in-memory (PIM) edge LLM accelerator using flexible hybrid numerical formats, iso-area low-precision PIM compute units, and operator-fused low-precision dataflows (achieving 4.9x, 2.0x, and 3.4x speedups over HBM-PIM, Ecco, and Pimba), formalize the joint hardware-dataflow optimization problem on a fixed silicon area budget $A_{\mathrm{NPU}} + A_{\mathrm{PIM}} \le A$, bank-level DRAM bandwidth $B_{\mathrm{PIM}}$, host-NPU bandwidth $B_{\mathrm{ext}}$, and layerwise quantization error constraint $\sum_{\ell=1}^L \epsilon_\ell(b_\ell) \le \delta$. Derive tight roofline-type latency and energy lower bounds accounting for runtime format-conversion (dequantization) overhead across prefill and decode phases, and determine whether an exact polynomial-time or constant-factor approximation algorithm exists for jointly selecting per-layer hybrid formats $b_\ell$, NPU-PIM operator partitioning, and fusion boundaries.

## Known

Rigorous co-design bounds for hybrid-precision NPU-PIM architectures directly inform next-generation edge inference silicon and bandwidth-bound scientific foundation-model deployment.

## Sources

- [P3-LLM: An Integrated NPU-PIM Accelerator for Edge LLM Inference Using Hybrid Numerical Formats (arXiv:2511.06838)](https://arxiv.org/abs/2511.06838)
