# Sample-Complexity and Interaction-Round Bounds for Human-in-the-Loop Intent-Guided Slice Discovery Under Noisy Feature-Graph Feedback

## Question

Motivated by SliceTune (He, Li, Wu, and Xu, arXiv:2612.10123v1, Dec 2026), which maps natural-language practitioner validation intents onto interpretable data attributes via a Feature Graph and updates slice search through interactive human feedback (enabling 14 practitioners to confirm more error-concentrated slices across broader attribute coverage in equal time and improve subgroup classification metrics across three benchmark tasks), formulate interactive intent-guided slice discovery as an active combinatorial search problem. Let $G = (V, E)$ be an attribute-relation Feature Graph over $m$ interpretable features, let $\mathcal{S}$ be the family of conjunctive slices of size at most $k$, and suppose a practitioner holds an unknown intent-weighted utility function $u: \mathcal{S} \to [0, 1]$ combining error disparity and semantic relevance, answering binary or pairwise relevance queries with noise rate $\eta < 1/2$. Establish tight upper and lower bounds on the minimum number of human interaction rounds $T(\varepsilon, \delta, m, k, \eta)$ needed to identify a diverse set of $r$ near-optimal slices with probability at least $1 - \delta$, and characterize when graph-structured attribute priors yield a strict asymptotic reduction in human-feedback complexity over unguided slice enumeration.

## Known

Quantifying the interaction complexity of intent-guided slice discovery links human-computer interaction design with formal guarantees for auditable ML model validation and failure-mode discovery.

## Sources

- [SliceTune: Supporting Interactive Intent-Guided Slice Finding for Model Validation (arXiv:2612.10123)](https://arxiv.org/abs/2612.10123)
