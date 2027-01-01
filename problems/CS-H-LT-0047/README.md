# Equivalence of Agnostic Transductive and PAC Learning Beyond Classification for General Bounded Losses

## Question

Let $\mathcal{X}$ be an instance domain, $\mathcal{Y}$ a label or output space, $\ell : \mathcal{Y} \times \mathcal{Y} \to [0,1]$ a general bounded loss function, and $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ a hypothesis class. Dughmi, Kalayci, and York (arXiv:2405.05190v2, ALT 2025) prove that (1) for agnostic learning under arbitrary bounded losses, PAC learning reduces to transductive learning up to low-order additive terms in error and sample complexity, and (2) for agnostic binary classification, the converse holds via symmetrization on the agnostic one-inclusion graph and empirical Rademacher complexity, establishing equivalence between the two models. While subsequent work (arXiv:2608.25326, Aug 2026) resolved the multiclass zero-one classification instance up to logarithmic factors using class-specific label-space reductions, no black-box or general PAC-to-transductive reduction is known for arbitrary bounded losses. Determine whether agnostic transductive learning is essentially equivalent to agnostic PAC learning for every bounded loss $\ell : \mathcal{Y} \times \mathcal{Y} \to [0,1]$ (including real-valued regression and structured prediction) without losing a multiplicative $1/\epsilon$ factor in sample complexity, or exhibit a bounded-loss hypothesis class that provably separates agnostic transductive and PAC sample complexities.

## Known

Transductive learners serve as foundational building blocks for optimal PAC learners in modern statistical learning theory, yet generic PAC-to-transductive reductions in the agnostic regime incur a $1/\epsilon$ blowup. Dughmi, Kalayci, and York (arXiv:2405.05190v2, ALT 2025) close this gap for binary classification and explicitly leave the broader equivalence beyond binary classification open, with general bounded losses still unresolved in 2026.

As stated in the primary source: "We leave as an intriguing open question whether our second result can be extended beyond binary classification to show the transductive and PAC models equivalent more broadly."

## Sources

- [Is Transductive Learning Equivalent to PAC Learning? (arXiv:2405.05190)](https://arxiv.org/abs/2405.05190)
