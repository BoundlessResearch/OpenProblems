# Architectural Expressivity vs. Scale Barrier for Permutation-Canonical and Barrier-Free Weight-Space Foundation Models

## Question

Evaluating the Theta weight-space transformer VAE (200M, 1B, and 3B checkpoints pretrained on 50,000 neural networks), Mai (arXiv:2612.32780v1, Dec 2026) finds that increasing model scale improves reconstruction yet fails to canonicalize neuron permutations (0/20 ViT retrieval vs. 20/20 for a permutation-invariant fingerprint) and worsens latent-interpolation loss barriers (up to 59% drop along language-model trajectories where raw weights lose at most 2%). Formalize and resolve Mai's architectural-design conjecture: prove an impossibility theorem showing that any per-row, bounded-window reconstruction encoder-decoder over neural-network weight matrices cannot achieve permutation-invariant canonicalization or zero-barrier linear mode connectivity in latent space regardless of parameter count, and characterize the minimal global equivariance or functional-alignment inductive bias required to provably eliminate the decoder interpolation barrier.

## Known

Weight-space foundation models promise rapid model merging, auditing, and scientific surrogate adaptation; separating scaling limits from local-window architectural obstructions directs principled metanetwork theory.

As stated in the primary source: "We conjecture that these limits stem from Theta's per-row, windowed reconstruction design rather than its scale, and we identify evaluation pitfalls that can reverse such conclusions."

## Sources

- [What Does the Latent Space of a Weight-Space Foundation Model Support? (arXiv:2612.32780)](https://arxiv.org/abs/2612.32780)
