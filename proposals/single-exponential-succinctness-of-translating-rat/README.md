# Single-Exponential Succinctness of Translating Rational Max-AC-GNNs to Modal Logic

## Question

Let $\mathcal{G}$ be a rational-weight Aggregate-Combine Graph Neural Network with componentwise max aggregation over out-neighbors and ReLU activation ($\text{max-AC-GNN}[\mathbb{Q}]$) over $\Pi$-labeled finite directed graphs, and let $\|\mathcal{G}\|$ denote its binary encoding size. By Theorem 8 of Kuusisto and Lutz (2026), $\text{max-AC-GNN}$ with ReLU has the same uniform vertex-classification expressive power as basic modal logic $\mathrm{ML}$.

Is it true that:
1. Every rational-weight ReLU $\text{max-AC-GNN}$ $\mathcal{G}$ can be translated to an equivalent $\mathrm{ML}$ formula $\varphi$ whose DAG size (number of distinct subformulas $|\mathrm{sub}(\varphi)|$) is at most single-exponential in $\|\mathcal{G}\|$, i.e. $|\mathrm{sub}(\varphi)| \le 2^{c_1 \|\mathcal{G}\|}$?
2. A single-exponential blowup cannot be avoided even in DAG subformula count $|\mathrm{sub}(\varphi)|$, i.e., there exists $c_2 \ge 1$ and arbitrarily large rational-weight ReLU $\text{max-AC-GNN}$s $\mathcal{G}$ such that every equivalent $\mathrm{ML}$ formula $\varphi$ satisfies $|\mathrm{sub}(\varphi)| \ge 2^{\|\mathcal{G}\|/c_2}$?

## Known

Kuusisto and Lutz (*Where Modal Logic Meets Machine Learning: Graph Neural Networks*, arXiv:2612.02011v1, Dec 2026; to appear in *Contemporary Modal Logic*, 2027) prove in Section 6.1 that every coordinate computed by a rational $\text{max-AC-GNN}$ has bit-length $O(\|\mathcal{G}\|^2)$ (Lemma 39) and every non-empty $\text{max-AC-GNN}$ accepts a tree of depth at most $L$ and bounded out-degree (Lemma 40), giving PSpace-completeness of emptiness (Theorem 41). However, their direct translation from $\text{max-AC-GNN}$ to $\mathrm{ML}$ via depth-bounded bisimulation characteristic formulas incurs a non-elementary blowup.

In Section 6.1 they state: *"We are not aware that the succinctness has been analyzed in the literature, but we conjecture that a translation with a single exponential blowup is possible based on Lemma 39, and that such a blowup cannot be avoided even when the size of a formula is taken to mean the number of its subformulas."*

Deduplication against the 5,535-problem catalogue and December 2026 arXiv (`ti:"Graph Neural Networks" AND ti:"Modal Logic"`, `all:"max-AC-GNN"`) and web searches found no duplicate and no resolution of this succinctness conjecture (whereas for sum-AC-GNNs, Nunn et al. arXiv:2405.00205 obtain polynomial translations into the counting linear-inequality logic $\mathcal{K}^\#$).

## Lean statement

Formalized in `AS1573.lean` as `AS1573.MaxACGNNToMLSingleExponentialSuccinctness`, defining finite $\Pi$-labeled directed graphs (`LabeledGraph`), basic modal logic syntax/semantics and distinct subformula DAG count (`MLFormula`, `evalML`, `subformulaCount`), rational-weight ReLU `MaxACGNN` forward evaluation and binary encoding size `gnnBitSize`, and five proved sanity lemmas (`mem_subformulas_self`, `subformulaCount_pos`, `gnnBitSize_pos`, `reluQ_nonneg`, `maxAgg_empty`). Compiles cleanly under Lean 4 / Mathlib `v4.36.0`.

## Sources

- [Where Modal Logic Meets Machine Learning: Graph Neural Networks (Kuusisto and Lutz, 2026)](https://arxiv.org/abs/2612.02011)
