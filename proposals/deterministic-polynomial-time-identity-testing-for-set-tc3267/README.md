# Deterministic Polynomial-Time Identity Testing for Set-Multilinear Integer Circuits Over Arbitrary Variable Partitions

## Question

Resolve the open problem **Deterministic Polynomial-Time Identity Testing for Set-Multilinear Integer Circuits Over Arbitrary Variable Partitions** in Algebraic Complexity and Derandomization — Polynomial Identity Testing. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch752D4D6.Domain6.TC3267_PolyTimeDetPITSetMultilinearInt` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3267` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Karthik Sheshadri (2026-12-01), arXiv:2612.00999v1 [cs.CC], Coefficient-space computation and arithmetic tensor complexity: Deterministic algorithms, integral descent, and smoothability (https://arxiv.org/abs/2612.00999) in Algebraic Complexity and Derandomization — Polynomial Identity Testing.

Background from the primary source abstract: Fast identity tests give alternatives between Boolean and arithmetic circuit lower bounds. If VP $\ne$ VNP, as two manuscripts announce, any alternative whose arithmetic branch follows from it says nothing about Boolean circuits. We prove one whose arithmetic branch lies beyond their quasipolynomial bounds: either NEXP $\not\subseteq$ P/poly, or for some $\delta>0$ the $m\times m$ permanent needs circuits over $\mathbb Q$ of bit length or degree $2^{m^\delta}$ for infinitely many $m$. Our identity test decides whether a set-multilinear integer circuit with $d$ groups of $m$ variables is zero in deterministic time $m^{\epsilon d}$ times a poly

Verbatim excerpt from the primary source abstract: "We find the Hilbert functions $(1,e,\binom{e+1}{2},g)$, $e\ge5$, whose algebras are all smoothable: $g\le3$ and $g\ge\binom{e+2}{3}-e-3$, in characteristic 0 and outside finitely many primes."

## Sources

- [Coefficient-space computation and arithmetic tensor complexity: Deterministic algorithms, integral descent, and smoothability (arXiv:2612.00999)](https://arxiv.org/abs/2612.00999)
