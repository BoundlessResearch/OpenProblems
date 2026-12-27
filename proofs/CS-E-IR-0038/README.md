# Ideal α-DCG is NP-hard at row support two

Bin Huang (@benny108), with OpenAI Codex assistance in the derivation, writing and Lean verification. AI-assisted research note for [Boundless Research CS-E-IR-0038](https://boundlessresearch.github.io/OpenProblems/data/p/CS-E-IR-0038.json). Catalogue attribution and [licence](https://github.com/BoundlessResearch/OpenProblems/blob/main/LICENSE). Pending independent review.

## Claim

For every fixed 0 < α < 1, outputting an exact ideal binary α-DCG ranking is NP-hard, even with exactly two intents per document and exactly three documents per intent. The reduction uses the full ranking and works with any strictly decreasing position discounts. In particular a polynomial-time algorithm for the catalogue's α=1/2 search task would imply P=NP.

[Liu, Chen and Yan, Theorem 3 and the discussion of row support two](https://arxiv.org/pdf/2611.10576) give hardness at three intents per document. Here we reverse the incidence roles and use a different source problem. [Holyer, The NP-Completeness of Edge-Coloring, SIAM J. Comput. 10 (1981), 718–720](https://doi.org/10.1137/0210055) proves NP-completeness of deciding whether a cubic graph admits a proper three-edge-colouring.

## Reduction and equality certificate

Let G be a nonempty simple cubic graph on 2n vertices. It has 3n edges by the degree sum. Make one intent for each vertex and one document per edge, relevant exactly to the two endpoint intents. Write q=1−α and w_j=1/log₂(j+2) at zero-based position j. Use all 3n positions.

Expand each position into two slots, both of weight w_j. An edge assigns one slot to each endpoint. Across its three appearances each vertex contributes the gains 1, q, q² in order. Hence every ranking assigns exactly 2n copies of each of these three gains. Temporarily forget which slots have to share an edge. The relaxed upper bound is

    U = 2 Σ_{b=0}² qᵇ Σ_{j=bn}^{(b+1)n−1} w_j .

Indeed, if a smaller gain occupies an earlier position than a larger one, swapping the two slots in the relaxation increases the objective by the product of two strictly positive differences. Sorting gives U. Because every gain multiplicity is a multiple of the two slots per position, neither block boundary splits a position. Thus equality requires both slots of every position in block b to carry qᵇ. No claim that a slot swap is a feasible document move is needed.

In an equality ranking, each vertex appears exactly once in each block, since it contributes each gain exactly once. Each block is therefore a perfect matching. Colour edges by block to obtain a proper three-edge-colouring. Conversely, at a cubic vertex all three colours must occur in a proper three-edge-colouring. The three colour classes are perfect matchings of size n. Concatenating them in any order attains U.

## Polynomial decision procedure given a ranking oracle

Construct the binary incidence matrix, invoke the optimizer once and check whether the three consecutive n-edge blocks are perfect matchings. In a yes instance **every** optimal permutation passes. In a no instance no permutation can pass. This test needs only the returned document indices. It never evaluates U or compares transcendental numbers. The matrix has 6n² entries, and construction and decoding are polynomial in the explicit graph size with the catalogue's list encodings. The empty graph can be accepted separately. This is hardness of the search task. The conclusion is conditional on P≠NP for nonexistence of a polynomial optimizer.

## Quantitative separation at α=1/2

Even a non-equality permutation has at least one strict inversion across distinct positions. Swapping just that inversion in the relaxation improves by at least

    δ = ln(2) / [4(3n+1) ln²(3n+1)] .

The smallest distinct gain gap is 1/4. The mean value theorem on the discount function gives the other factor, since the magnitude of its derivative decreases. Thus any non-equality ranking scores at most U−δ. Since U≤6n, an FPTAS returning a feasible ranking would also decide the colouring problem. For example set ε=1/[100(3n+1)^4]. Then 6nε<δ by ln(2)>1/2 and ln(3n+1)<3n+1. On yes instances a (1−ε) guarantee forces equality, and 1/ε is polynomial. This argument does not cover α=1, where two gain levels coincide.

## Scope of the auxiliary Lean proof

[Proof.lean](Proof.lean) imports the repository MachineModel. With that module built and available on LEAN_PATH, run `python3 tools/br_github.py check proofs/CS-E-IR-0038/Proof.lean` under Lean 4.36.0.

At α = 1/2 the three gains scaled by four are 4, 2 and 1. For ordered field weights choose cutoffs u > v strictly separating successive blocks. Give levels prices 2u+v, v and 0. The ideal level maximizes weighted gain minus price in each slot. Prices cancel globally because actual and ideal level lists are permutations.

* Slots.Graph.equivalence connects attainment and colouring. Slots.Graph.scoreIdentity connects the slot sum to four times the position score.
* Slots.Graph.matrixTest treats a finite incidence matrix and ranking bijection. Slots.Graph.Wire.oracleTest decodes the output bits. Slots.Graph.Machine.fpScans bounds specific machine and scanning costs under its oracle assumptions.
* Slots.Graph.stability and nearCeiling quantify the loss. With each weight at least d > 0 away from its adjacent cutoffs, every misplaced slot loses at least d after pricing. Each improper vertex has a misplaced slot. Thus 4S + dB ≤ 4U for ranking score S and B improper vertices. If only one vertex were improper, removing all other rows would cancel identical level multisets. Its remaining three levels must therefore be distinct, a contradiction. Consequently U−S < d/2 suffices for a proper colouring.

The general α argument, logarithmic specialization, application of Holyer's theorem and full machine composition are paper arguments. The Lean development proves auxiliary results under explicit hypotheses. It does not declare BR.solution or decide the curated FP proposition. The new claim for review is the conditional reduction at support two. No unconditional separation of P from NP is claimed.
