# Sample and Decomposition Complexity Bounds for Modular Neuro-Symbolic Formal Specification Extraction From Ambiguous Natural Language

## Question

Motivated by Expecto (Lee and Heo, PLDI 2026, arXiv:2612.40337v1), which uses top-down modular neuro-symbolic synthesis into a concise specification DSL to extract formal functional oracles from natural-language requirements (improving specification accuracy over monolithic LLM prompting and detecting more real Defects4J bugs), formalize modular specification extraction as an active learning and program-synthesis problem. Given an unknown target specification $\Phi^*$ in a compositional DSL of AST size $s$ and treewidth $w$, a noisy natural-language-to-subspec proposal oracle with per-module error rate $\eta < 1/2$, and an execution/counterexample verifier over input-output tests, derive tight query-complexity and soundness bounds comparing top-down modular decomposition against monolithic synthesis, and determine the exact threshold in $(\eta, w)$ above which ambiguity in sub-specification interfaces prevents polynomial-query recovery of a bug-detecting oracle equivalent to $\Phi^*$.

## Known

Quantifying when modular neuro-symbolic decomposition overcomes natural-language ambiguity is foundational to trustworthy specification-driven development and automated verification of scientific software.

## Sources

- [Expecto: Extracting Formal Specifications from Natural Language Description for Trustworthy Oracles (arXiv:2612.40337)](https://arxiv.org/abs/2612.40337)
