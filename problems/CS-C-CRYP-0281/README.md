# Optimal Proof-Size and Prover-Overhead Bounds for Post-Quantum Transparent Commit-and-Prove SNARKs Without Pairings

## Question

Consider a Commit-and-Prove Succinct Non-Interactive Argument of Knowledge (CP-SNARK) for an NP relation $\mathcal{R}$ of circuit size $N$ over witness $w$ whose prefix $w_{\mathrm{com}}$ of length $M$ is already bound by an external cryptographic commitment $c = \mathrm{Com}(w_{\mathrm{com}}; r)$ (such as pre-committed ML model weights or audited state roots). Lycklama, Viand, Avramov, Kuchler, and Hithnawi (arXiv:2409.12055v3, Artemis) avoid re-evaluating $\mathrm{Com}$ inside the SNARK circuit and avoid rigid commitment-specific linking proofs by directly linking witness values to external commitments across transparent, pairing-free, plausibly post-quantum proof systems. Establish tight theoretical limits for universal transparent post-quantum CP-SNARKs: (1) determine the minimum additive linking overhead in proof size, verifier time, and prover field/hash operations as a function of $(M, N, \lambda)$ required to achieve adaptive knowledge soundness in the quantum random oracle model (QROM) for hash-based and lattice-based external commitments without pairings or trusted setup; and (2) prove or refute whether universal black-box linking across heterogeneous external commitment schemes can achieve $O(\lambda \log M)$ proof size and $O(M)$ prover work with zero asymptotic blowup relative to the underlying IOP.

## Known

Verifiable machine learning inference, reproducible scientific audit logs, and post-quantum credential systems rely on binding zero-knowledge proofs to large pre-committed datasets or model weights without prohibitive in-circuit hashing. Lycklama et al. (arXiv:2409.12055v3, Dec 2026) introduce Artemis for pairing-free transparent CP-SNARKs, leaving tight QROM lower bounds and universal black-box linking optimality open.

## Sources

- [Artemis: Efficient Commit-and-Prove SNARKs (arXiv:2409.12055)](https://arxiv.org/abs/2409.12055)
