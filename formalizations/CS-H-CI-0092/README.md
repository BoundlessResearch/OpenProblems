# C8 · Shapley contrasts under heavy-tailed bundle outcomes

Bin Huang ([@benny108](https://github.com/benny108), [ORCID](https://orcid.org/0009-0003-6759-8393)). OpenAI Codex assisted with the derivation, Lean development and writing.

[Boundless Research, CS-H-CI-0092](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0092.json) asks for a minimax rate combining Shapley decomposition, compound treatments and heavy tails. This proposes a directional squared-error formulation. Each coordinate is recovered by choosing a unit vector. The allocation may depend on the direction. Simultaneous vector risk with growing dimension and unknown scales remain separate questions.

## Observation model

For a coalition S of the d treatments, a fresh query gives a real outcome with mean v(S) and absolute p-th moment at most s(S)^p, for known positive scales and 1 < p ≤ 2. This treats the intervention mean as identified by design. The budget n counts outcomes. Computing allocation weights is outside the sampling budget.

The first clause expands the directional Shapley target a·φ(v) as a sum of c(S)v(S). The coefficients come from the permutation definition, including the empty and full bundles. Define B = Σ |c(S)| s(S). If B vanishes the contrast is identically zero.

## Allocation and upper bound

For B positive, draw S with probability q(S) = |c(S)| s(S)/B. Clause two verifies normalization, calibration and the smallest possible uniform envelope t satisfying |c(S)| s(S) ≤ t q(S) for all S. Zero coefficients require no queries.

For each observation Y form X = sign(c(S)) Y/s(S). The Design fields express frequencies and first and absolute moments as integrals over each cell, avoiding conditional expectations at null cells. Independent fresh draws suffice. The proof only needs zero pairwise covariance after truncation at each common threshold. The estimator uses the observed coalition and outcome, scales, p and contrast. It discards scores of magnitude greater than T = n^(1/p) and multiplies the resulting average by B.

Clause three bounds MSE by 2 B² n^(-2(p−1)/p). The normalized score has mean a·φ(v)/B and absolute p-th moment at most one. Truncation costs at most T/n in bias and T²/n in single-draw second moment.

## Lower bound

Clause four grants the estimator a random seed and the entire table of potential responses on every round. The two worlds have independent Bernoulli spikes of probability 1/(2n) across rounds. On a spike, all cells return the common world sign times sign(c(S)) s(S) T. Otherwise all return zero. Each cell respects its moment budget. The targets are ±BT/(2n). With probability at least 1/2 every response is zero, forcing maximum MSE at least B² n^(-2(p−1)/p)/8. The Lean statement assumes integrable losses over the seed. Infinite risk already satisfies the bound.

An adaptive one-query procedure can be replayed from these tables by revealing its chosen entry each round. The full-table inequality is proved directly. The replay interpretation explains its relevance to adaptive sampling.

## Context

[Bubeck, Cesa-Bianchi and Lugosi](https://arxiv.org/abs/1209.1727) study truncated means under weak moments in bandit problems. [ShapleyOG](https://arxiv.org/abs/2611.07173) studies adaptive coalition selection with a Gaussian process surrogate. The result here concerns an unrestricted moment class and a specified linear contrast.
