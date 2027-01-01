# Constructive Noncommutative Adamyan-Arov-Krein Theory for Spectral-Norm Approximate Minimization of Multi-Letter Weighted Finite Automata

## Question

Let $\Sigma$ be a finite alphabet with $|\Sigma| \ge 2$, and let $f : \Sigma^* \to \mathbb{R}$ be a rational formal power series realized by a multi-letter weighted finite automaton (WFA) $A$ of dimension $n$, with associated noncommutative Hankel operator $H_f$ acting on the full Fock space $\ell^2(\Sigma^*)$. Lacroce, Panangaden, and Rabusseau (arXiv:2206.00172v1, LearnAut 2022) reformulate spectral-norm approximate minimization of multi-letter WFAs in terms of noncommutative Hankel operators and multivariable operator theory (first step), noting that unlike the single-letter case where the classical Adamyan-Arov-Krein (AAK) theorem yields an exact closed-form optimal rank-$k$ Hankel approximant achieving the $(k+1)$-th singular value $\sigma_{k+1}(H_f)$, no constructive multi-letter AAK theorem is known. For a target state dimension $k < n$, establish a constructive noncommutative AAK approximation theorem that either characterizes and computes a dimension-$k$ multi-letter WFA $A_k$ minimizing the Hankel operator norm $\|H_f - H_{f_{A_k}}\|_{\mathrm{op}}$ (and matching the noncommutative singular value lower bound up to an explicit tight factor), or proves a strict separation between the infimal Hankel-norm WFA approximation error and $\sigma_{k+1}(H_f)$ for $|\Sigma| \ge 2$.

## Known

Approximate minimization of weighted finite automata provides principled model compression and distillation for formal-language models and recurrent neural networks extracted as WFAs. Lacroce, Panangaden, and Rabusseau (arXiv:2206.00172v1) complete the multivariable operator-theoretic reformulation while explicitly leaving the constructive multi-letter AAK approximate minimization theorem open, with subsequent work confirming it remains unresolved.

As stated in the primary source: "In this paper, we successfully tackle the first step, while the second challenge remains open."

## Sources

- [Towards an AAK Theory Approach to Approximate Minimization in the Multi-Letter Case (arXiv:2206.00172)](https://arxiv.org/abs/2206.00172)
