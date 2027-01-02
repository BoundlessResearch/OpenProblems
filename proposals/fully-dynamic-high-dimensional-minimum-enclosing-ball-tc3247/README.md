# Fully Dynamic High-Dimensional Minimum Enclosing Ball Approximation Strictly Beating the 2/sqrt(e) Streaming Barrier in Polylogarithmic Update Time

## Question

Resolve the open problem **Fully Dynamic High-Dimensional Minimum Enclosing Ball Approximation Strictly Beating the 2/sqrt(e) Streaming Barrier in Polylogarithmic Update Time** in Dynamic Geometric Algorithms and High-Dimensional Approximation. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch747D4D6.Domain6.TC3247_DynamicMEBBeyondStreamingBarrier` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3247` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Jeff Giliberti, MohammadTaghi Hajiaghayi, Morteza Monemizadeh (2026-12-09), arXiv:2612.12054v2 [cs.DS], Minimum Enclosing Balls in High Dimensions: Optimal Approximation Across Models (https://arxiv.org/abs/2612.12054) in Dynamic Geometric Algorithms and High-Dimensional Approximation.

Background from the primary source abstract: We study the minimum enclosing ball (MEB) problem in high-dimensional Euclidean space under three data models: insertion-only streaming, sliding windows, and fully dynamic updates. Our main result establishes the optimal approximation threshold of $2/\sqrt\approx 1.213061$ for MEB in both the streaming and sliding-window models. For every fixed $\varepsilon>0$, we give a deterministic one-pass algorithm achieving a $(2/\sqrt+\varepsilon)$-approximation using space linear in the dimension and independent of the stream length. Conversely, we prove that any randomized streaming algorithm achieving a factor strictly smaller than $2/\sqrt{\mathrm e}$ requires polynomial space, even for radius estimation on constant-spread inputs in logarithmic dimension. This closes the gap between the $(1+\sqrt2)/2\approx 1.207107$ lower bound of Agarwal and Sharathkumar [Algorithmica~'15] and the $1.22$ upper bound of Chan and Pathak [Computational Geometry~'14]. Our upper and lower bounds stem from a sharp geometric inequality relating the minimum enclosing balls of nested point sets. A variational argument identifies the exact constant, while nearly extremal configurations yield hard instances forcing any algorithm to use polynomial space. We also give a deterministic fully dynamic data structure maintaining a $(2/\sqrt+\varepsilon)$-approximate MEB on $n$ points in $d$ dimensions with $O(d\varepsilon^-3\log n)$ worst-case update time and $O(dn)$ space. This improves upon the randomized $1.22$-approximation of Chan and Pathak. The key idea is to maintain averages of squared distances that remain valid under deletions and compose across the data structure without accumulating approximation error.

Verbatim excerpt from the primary source abstract: "The key idea is to maintain averages of squared distances that remain valid under deletions and compose across the data structure without accumulating approximation error."

## Sources

- [Minimum Enclosing Balls in High Dimensions: Optimal Approximation Across Models (arXiv:2612.12054)](https://arxiv.org/abs/2612.12054)
