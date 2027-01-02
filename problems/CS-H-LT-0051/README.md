# Rank of the World Conjecture for Compact Task-Stratified Linear Ambient Subspaces Across Frozen Foundation Models

## Question

Liang et al. (arXiv:2612.47086v2, Dec 2026) demonstrate that a single static affine relay $z_t = W x_t + b$ trained via causal cross-tokenizer alignment and output KL distillation transfers internal representations between frozen large language models of up to 31B parameters across distinct model families and tokenizers, exposing a task-dependent linear-bottleneck bandwidth hierarchy in which multi-step mathematical reasoning requires roughly 4x the rank of reading comprehension. Formalize and prove or refute the Rank of the World conjecture: given a distribution over tasks $\mathcal{T}$ with intrinsic complexity hierarchy and two independently trained foundation models $f_1, f_2$ achieving excess risk at most $\varepsilon$ on $\mathcal{T}$, characterize the minimal ambient rank $r^*(\mathcal{T}, \varepsilon)$ such that an affine map $z = W h_1(x) + b$ of rank $r^*$ preserves downstream KL divergence within $\delta$ on $f_2$, and prove upper and lower bounds separating $r^*$ across compositional reasoning versus retrieval-style task classes.

## Known

Understanding when nonlinear neural representations support low-rank affine inter-model bridges illuminates representation universality, latent-space model stitching, and efficient cross-model scientific knowledge transfer.

As stated in the primary source: "Together, these findings motivate the Rank of the World conjecture: even if shared Platonic representations are intrinsically nonlinear, they can be linearly embedded into a compact, task-stratified linear ambient subspace transferable across models."

## Sources

- [Synthetic Corpus Callosum: Generative Affine Relays Beyond Plato's Key and the Rank of the World Conjecture (arXiv:2612.47086)](https://arxiv.org/abs/2612.47086)
