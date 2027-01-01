# Behavioral Continuity Guarantees and Lifecycle Cost Bounds for Coding-Agent Software Regeneration

## Question

In coding-agent software engineering, regeneration replaces an existing implementation $P_t$ with a newly synthesized implementation $P_{t+1} = \mathcal{A}(S_t, T_t, O_t)$ generated from preserved specifications $S_t$, test suites $T_t$, architectural constraints, and operational records $O_t$ rather than incrementally patching $P_t$. As Treude (arXiv:2611.04383v1) shows, $P_t$ typically encodes tacit production knowledge (post-incident safeguards, undocumented invariants, and edge-case semantics) absent from $(S_t, T_t, O_t)$, so $P_{t+1}$ can pass $T_t$ yet silently lose critical production behaviors across repeated replacements. Formulate a rigorous behavioral-continuity model characterizing the minimal specification, invariant, and trace-mining artifacts required to bound silent behavioral regression probability across $k$ consecutive regenerations, and establish quantitative lifecycle cost conditions identifying when repeated regeneration strictly reduces total engineering effort rather than shifting it into artifact curation and verification.

## Known

As autonomous coding agents make full-module code regeneration inexpensive, software engineering faces a structural shift from code maintenance to specification and verification stewardship. Formal continuity conditions and lifecycle cost thresholds are needed to make disposable implementations safe in production.

As stated in the primary source: "This leaves open how to establish continuity across replacements and whether regeneration reduces maintenance effort or shifts it to the artifacts and processes that support it."

## Sources

- [Disposable Implementations: What Is Software Engineering For? (arXiv:2611.04383)](https://arxiv.org/abs/2611.04383)
