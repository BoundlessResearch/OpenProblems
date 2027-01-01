# Formal Work-Span Optimality and Algorithmic-Reasoning Separation Bounds for LLM-Synthesized Parallel Programs

## Question

Consider automated parallel program synthesis in the fork-join work-span model (work $W(n)$, span $D(n)$ on $P$ processors), where an autoregressive code-generation model maps a sequential specification or reference implementation to a shared-memory parallel implementation (Ding et al., arXiv:2612.27238v1). Empirical evaluation on PABench across 1,000 parallel generations at $P = 192$ workers reveals a striking structural gap: 669 programs pass correctness checks and 644 beat the sequential baseline, yet only 145 outperform expert parallel implementations. Establish a rigorous theoretical characterization answering: (1) which structural classes of sequential algorithms allow local syntactic or bounded-depth AST transformations into work-efficient polylogarithmic-span ($W = O(T_{\mathrm{seq}})$, $D = O(\log^c n)$) parallel programs versus those requiring global algorithmic redesign (such as prefix-doubling, contraction, or symmetry breaking); and (2) formal verification-complexity bounds for certifying both race-freedom and asymptotic work-span optimality of LLM-synthesized fork-join programs against expert parallel lower bounds.

## Known

High-performance scientific computing increasingly looks to LLMs to synthesize scalable multi-core code, yet beating sequential baselines does not imply asymptotic work-span optimality. Ding et al. (arXiv:2612.27238v1, Oct 2026) quantify this expert-parallel gap on PABench at 192 workers, leaving open formal algorithmic-transformation hierarchies and automated work-span certification bounds.

## Sources

- [Benchmarking Large Language Models on Parallel Algorithmic Reasoning (arXiv:2612.27238)](https://arxiv.org/abs/2612.27238)
