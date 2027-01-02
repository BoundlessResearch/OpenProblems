# Deterministic Uniform-Price AMM Batch Auction Achieving Optimal Square-Root Volume Loss Under Weak Quantity Incentive Compatibility

## Question

Resolve the open problem **Deterministic Uniform-Price AMM Batch Auction Achieving Optimal Square-Root Volume Loss Under Weak Quantity Incentive Compatibility** in Algorithmic Game Theory and Market Design — Uniform-Price AMM Batch Auctions. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch753D4D6.Domain6.TC3271_DetUniformPriceAMMOptimalVolume` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3271` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Jing Chen, Zhike Peng (2026-12-23), arXiv:2612.39522v1 [cs.GT], Uniform-Price Mechanism Design for AMMs with Optimal Volume Guarantees (https://arxiv.org/abs/2612.39522) in Algorithmic Game Theory and Market Design — Uniform-Price AMM Batch Auctions.

Background from the primary source abstract: A uniform-price batch auction can match buyers and sellers directly and clear the remaining imbalance against an automated market maker (AMM). We study how much feasible volume the auction must forgo to limit price manipulation and discourage quantity withholding. The pool's reserve product must not decrease after clearing. Users have private unit values or costs and private target quantities. Trading volume is the sum of users' executed quantities. Let $V^*$ denote the maximum feasible volume on submitted orders. We construct a randomized uniform-price mechanism using consensus and certification. It computes prices from orders outside each p

Verbatim excerpt from the primary source abstract: "Reusing market data across price calculations yields the same guarantees in $O(N\log(N+1))$ exact arithmetic operations and comparisons for $N$ users."

## Sources

- [Uniform-Price Mechanism Design for AMMs with Optimal Volume Guarantees (arXiv:2612.39522)](https://arxiv.org/abs/2612.39522)
