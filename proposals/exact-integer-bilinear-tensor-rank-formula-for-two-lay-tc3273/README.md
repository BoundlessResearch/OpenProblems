# Exact Integer Bilinear Tensor Rank Formula for Two-Layer Matrix Multiplication Boundary Tensors

## Question

Resolve the open problem **Exact Integer Bilinear Tensor Rank Formula for Two-Layer Matrix Multiplication Boundary Tensors** in Algebraic Complexity — Matrix Multiplication Boundary Tensor Rank. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch754D4D6.Domain6.TC3273_TwoLayerMMBoundaryExactIntegerRank` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3273` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Shuyang Fan, Ze Wang (2026-12-06), arXiv:2612.09548v1 [cs.CC], Exact Rank of the One-Layer Boundary of Matrix Multiplication (https://arxiv.org/abs/2612.09548) in Algebraic Complexity — Matrix Multiplication Boundary Tensor Rank.

Background from the primary source abstract: Consider the part of a $3\times3$ matrix product left after subtracting the embedded product of its leading $2\times2$ blocks. Its 19 coordinate monomials can be evaluated in 17 products of linear forms. This is the minimum for a bilinear algorithm over every field. Deleting the single contribution $A_{33}B_{33}$ to the bottom-right output raises the optimum to 18. Adjoining one index to each of the three index sets of an $a\times b$ by $b\times c$ product gives a boundary of exact tensor rank $ab+bc+ca+\max(a+b,b+c,c+a)+1$. Deleting the corner increases the rank by one precisely when $\min(a,b,c)\ge2$. More generally, if the three edge pairi

Verbatim excerpt from the primary source abstract: "Eliminating the old matrix blocks and analyzing three slices of the remainder give matching lower bounds."

## Sources

- [Exact Rank of the One-Layer Boundary of Matrix Multiplication (arXiv:2612.09548)](https://arxiv.org/abs/2612.09548)
