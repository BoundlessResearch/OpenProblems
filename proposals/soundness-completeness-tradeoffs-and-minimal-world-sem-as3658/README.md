# Soundness-Completeness Tradeoffs and Minimal World-Semantics for Compiling Natural-Language Reasoning Traces into Checked Programs

## Question

Consider a trace-compilation pipeline (as in Tracepiler / Ore, Gao and Si, arXiv:2612.05963v1) that translates a natural-language reasoning trace $\tau = (s_1, \dots, s_m)$ into an imperative program of world-updating actions $(a_1, \dots, a_m)$, where each step $a_i$ carries two formal proof obligations checked by a small trusted kernel: (1) global validity (its claim follows from the current reasoning world $W_{i-1}$) and (2) local justification fidelity (its claim follows from the explicit premises cited by step $s_i$), with countermodel-refuted claims withdrawn to preserve consistency of $W_i$. Formulate a formal programming-languages semantics and decidability characterization for trace-checking languages with world withdrawal and untrusted prover search: establish necessary and sufficient conditions on the domain library and obligation-checker fragments under which the first-error localization verdict is confluent and invariant to equivalent trace-to-program rewritings, and bound the false-rejection rate (incompleteness) induced by bounded untrusted proof search on olympiad-level algebraic and number-theoretic traces.

## Known

Treating LLM chain-of-thought traces as typed programs with small-kernel proof obligations offers a principled alternative to brittle LLM-as-a-judge evaluation, yet formal guarantees on rewrite invariance, withdrawal confluence, and search-bounded completeness remain open.

## Sources

- [Tracepiler: Reasoning Traces as Programs: A Language and Checked Verdicts for Natural-Language Reasoning (arXiv:2612.05963)](https://arxiv.org/abs/2612.05963)
