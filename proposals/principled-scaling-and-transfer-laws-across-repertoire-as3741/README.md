# Principled Scaling and Transfer Laws Across Repertoire Diversity, Model Scale, and Domain Specialization for Single-Domain Antibody Foundation Models

## Question

Ye et al. (arXiv:2612.44950v2, Dec 2026) train sequence-native single-domain antibody (VHH) foundation models (VHHlex at 300M, 600M, and 6B parameters plus retrieval-augmented VHHlex-RAR-600M) on DualHCAb-138M (roughly 138 million unique camelid VHH and immunized human heavy-chain-only antibody sequences) and evaluate on the 20-task VHHCompass benchmark, observing that domain specialization improves 50 of 60 matched comparisons whereas only 6 of 20 downstream tasks improve monotonically with parameter count. Formulate and prove a quantitative scaling and transfer-risk bound linking repertoire phylogenetic/germline diversity $D$, model capacity $N$, and domain-specialization fraction $\rho$ to out-of-distribution antigen-binding and structural-ranking risk $\mathcal{R}_{\mathrm{OOD}}(D, N, \rho)$ on unseen epitopes, characterizing the exact phase boundary where scaling $N$ saturates unless repertoire diversity $D$ or retrieval augmentation grows.

## Known

Establishing rigorous scaling and transfer laws for immune-repertoire foundation models guides compute-optimal corpus curation and zero-shot therapeutic nanobody design across unseen antigen families.

As stated in the primary source: "In particular, how biological repertoire diversity, model scale, and domain specialization contribute to transferable representations remains an open question."

## Sources

- [Sequence-Native Foundation Models for Single-Domain Antibody Representation and Design (arXiv:2612.44950)](https://arxiv.org/abs/2612.44950)
