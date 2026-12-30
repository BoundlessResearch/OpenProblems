# Decidability of Discrete-Time Model Checking for Two-Clock One-Parameter PTAs Against Nest-Free Existential Reachability Ext-HyperPTCTL

## Question

Consider a parametric timed automaton (PTA) $\mathcal{A}$ in the $(n, \ast, m)$ classification—having $n$ parametric clocks, arbitrarily many non-parametric clocks, and $m$ timing parameters—evaluated under **discrete-time semantics** ($\mathbb{T} = \mathbb{N}$ for timestamps and delays, while parameters range over $\mathbb{Q}_{\ge 0}$). In `Ext-HyperPTCTL`, paths are synchronous infinite non-Zeno executions $\pi_1, \dots, \pi_k$ equipped with a total preorder interleaving simultaneous zero-delay jumps, extended with rising-edge action counters $\mathit{COUNT}(a_\pi)$ (including linear and modular constraints) and timestamps $\mathit{LAST}(a_\pi)$.

Let `Nest-Free \exists_p-\exists\Diamond Ext-HyperPTCTL` denote the nest-free fragment whose temporal formulas use only existential path quantification and timed reachability ($\exists\pi_1, \pi_2.\, \mathbf{E}_{\sim c}\Diamond \mathcal{B}$).

**Open Problem (`arXiv:2407.21321v1`, Section 6.3):** Is model checking a $(2, \ast, 1)$-PTA over discrete time ($\mathbb{T} = \mathbb{N}$) against a **non-parametric** `Nest-Free \exists_p-\exists\Diamond Ext-HyperPTCTL` formula with at most $2$ path quantifiers per temporal-level formula decidable?

## Known

- Waga and André (`arXiv:2407.21321v1`, Theorem 6.3) proved that over discrete time ($\mathbb{T} = \mathbb{N}$), model checking a $(1, \ast, 1)$-PTA against a non-parametric `Nest-Free \exists_p-\exists\Diamond Ext-HyperPTCTL` formula with at most $2$ path quantifiers per temporal-level formula **is decidable** (EXPSPACE-complete via reduction to discrete-time reachability-emptiness of $(2, \ast, 1)$-PTAs, Göller–Haase 2021).
- In contrast, allowing general timed-until ($\exists\mathcal{U}$) instead of reachability ($\exists\Diamond$) even in non-parametric `Nest-Free \exists_p-HyperPTCTL` without `LAST`/`COUNT` makes discrete-time model checking **undecidable** for $(2, 0, 1)$-PTAs with $2$ path quantifiers (`arXiv:2407.21321v1`, Theorem 6.4, by encoding $(4, 0, 1)$-PTA reachability-emptiness).
- Over continuous time ($\mathbb{T} = \mathbb{R}_{\ge 0}$), model checking $(1, \ast, 1)$-PTAs against non-parametric `Nest-Free \exists_p-HyperPTCTL` becomes undecidable already with $3$ path quantifiers (`arXiv:2407.21321v1`, Corollary 6.2), and general `Nest-Free \exists_p-HyperPTCTL` is undecidable for arbitrary PTAs.

In the primary source ([arXiv:2407.21321](https://arxiv.org/abs/2407.21321)), the authors state verbatim: "While the general model checking (and thus synthesis) problem is undecidable, we show that a large part of our extended (yet nest-free) fragment is decidable, provided the parameters only appear in the property, not in the model."

## Sources

- Masaki Waga and Étienne André, "Hyper parametric timed CTL", [arXiv:2407.21321v1](https://arxiv.org/abs/2407.21321), Jul 2024 (Accepted to EMSOFT 2024), Section 6.3.
