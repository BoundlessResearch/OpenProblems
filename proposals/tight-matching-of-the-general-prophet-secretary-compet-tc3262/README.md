# Tight Matching of the General Prophet Secretary Competitive Ratio to the One-Special-Item Variational Barrier

## Question

Resolve the open problem **Tight Matching of the General Prophet Secretary Competitive Ratio to the One-Special-Item Variational Barrier** in Algorithmic Game Theory and Optimal Stopping — Prophet Secretary. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch751D4D6.Domain6.TC3262_GeneralProphetSecretaryTightThreshold` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3262` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Shi Li, Zihao Liang, Jia Ye (2026-12-15), arXiv:2612.24472v1 [cs.GT], Prophet Secretary with One Special Item (https://arxiv.org/abs/2612.24472) in Algorithmic Game Theory and Optimal Stopping — Prophet Secretary.

Background from the primary source abstract: We study the prophet secretary problem with $n$ i.i.d. ordinary items and one special item with a known deterministic value, all arriving in uniformly random order. This model differs from the i.i.d. setting by a single item, yet the strongest known upper bounds for prophet secretary come from instances of this form. For the bounded sparse regime, where ordinary values are bounded and exceed the special value with probability $O(1/n)$, we give an explicit single-threshold policy with competitive ratio $\Gamma-O(1/n)$, where $\Gamma\approx0.7222818$. Its analysis reduces, through a Bernoulli representation of the ordinary items, to a scalar in

Verbatim excerpt from the primary source abstract: "Since the hard instances are prophet secretary instances, $\Gamma^{\mathrm{opt}}$ also bounds the competitive ratio for prophet secretary, and this upper bound lies below the earlier bound of $0.7235$."

## Sources

- [Prophet Secretary with One Special Item (arXiv:2612.24472)](https://arxiv.org/abs/2612.24472)
