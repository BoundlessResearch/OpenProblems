# Deterministic Polynomial-Time FPTAS for Counting Binary Matrices with Prescribed Uniform Row and Column Margins

## Question

Resolve the open problem **Deterministic Polynomial-Time FPTAS for Counting Binary Matrices with Prescribed Uniform Row and Column Margins** in Counting Complexity — Prescribed-Margin Matrix Counting. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch758D4D6.Domain6.TC3291_BinaryMatrixUniformMarginsFPTAS` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3291` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Chenghua Liu, Boning Meng (2026-12-21), arXiv:2612.34544v1 [cs.CC], A Complexity Dichotomy for Counting Matrices with Prescribed Margins (https://arxiv.org/abs/2612.34544) in Counting Complexity — Prescribed-Margin Matrix Counting.

Background from the primary source abstract: We introduce a unified model for weighted counting of matrices with prescribed row and column sums. The local weights are specified by a fixed rational generating function $F(z)=\sum_{t\ge0}w_tz^t$, with $w_t\in\mathbb{Z}_{\ge0}$ and $w_0=1$. For unary margins, we prove a complexity dichotomy: evaluation is polynomial-time computable when $F=1$ and $\#P$-complete otherwise, under polynomial-time nonadaptive Turing reductions. Hardness holds even for positive margins with all column sums equal. As consequences, we prove $\#P$-completeness for three basic problems: counting binary matrices with prescribed margins, nonnegative integer contingency tables with unary margins, and labelled simple graphs with prescribed degrees. The proof combines a margin replication identity with an effective nonvanishing criterion. We also give applications to unary Kostka and Littlewood--Richardson coefficients and extend the framework to other local rules and higher-dimensional arrays.

Verbatim excerpt from the primary source abstract: "We also give applications to unary Kostka and Littlewood--Richardson coefficients and extend the framework to other local rules and higher-dimensional arrays."

## Sources

- [A Complexity Dichotomy for Counting Matrices with Prescribed Margins (arXiv:2612.34544)](https://arxiv.org/abs/2612.34544)
