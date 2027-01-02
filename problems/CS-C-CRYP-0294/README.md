# Tight Prover-Time, Soundness, and Exact-Rounding Trade-Offs for Post-Quantum Zero-Knowledge Floating-Point LLM Inference

## Question

Khodaiemehr, Bagheri, and Feng (arXiv:2612.06368v1, Dec 2026) construct a succinct hash-based post-quantum zero-knowledge proof for exact-accumulation, single-rounding bf16 language-model inference by packing lookup tables as rows of a single Reed-Solomon code checked via one folding proof, achieving 128-bit classical / 64-bit quantum soundness (GPT-2 small: 53 min proving on 2 cores, 51.6 MiB proof, 5.7 s verification) under an explicit masking condition. Resolve two foundational cryptographic questions for verifiable scientific and LLM floating-point inference of circuit size $S$ (parameters $P$, precision $b$-bit IEEE/bf16): (1) tighten post-quantum soundness and zero-knowledge analysis of batched multi-table Reed-Solomon folding in the Quantum Random Oracle Model (QROM) to achieve full 128-bit quantum security without square-root proof-size blowup or extra masking assumptions; and (2) establish tight prover-time and memory lower bounds for proving exact IEEE-754 fused-multiply-add rounding semantics over $P$-parameter transformers.

## Known

Cryptographically verifiable floating-point AI inference ensures integrity and reproducibility of proprietary scientific and medical foundation-model APIs against silent model substitution.

## Sources

- [Succinct Post-Quantum Zero-Knowledge Proofs of Floating-Point Language-Model Inference (arXiv:2612.06368)](https://arxiv.org/abs/2612.06368)
