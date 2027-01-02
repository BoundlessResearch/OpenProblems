# Polynomial-Time Nash Equilibrium Data Pricing for Heterogeneous Leontief Buyers Across Multiple Sellers

## Question

Resolve the open problem **Polynomial-Time Nash Equilibrium Data Pricing for Heterogeneous Leontief Buyers Across Multiple Sellers** in Algorithmic Game Theory — Non-Rivalrous Data Market Equilibrium. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch754D4D6.Domain6.TC3274_HeterogeneousLeontiefDataPricingPolyTime` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3274` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Pooja Kulkarni, Parnian Shahkar, Ruta Mehta (2026-12-23), arXiv:2612.38478v1 [cs.GT], How to Price Data: A Market Equilibrium Based Approach (https://arxiv.org/abs/2612.38478) in Algorithmic Game Theory — Non-Rivalrous Data Market Equilibrium.

Background from the primary source abstract: High-quality data is a key input to modern machine learning models, leading to the emergence of platforms that facilitate the buying and selling of data. A central challenge in these platforms is how the data is priced to balance the interests of both buyers and sellers. Traditional market equilibrium notions, where demand meets supply are commonly used to price goods but do not extend naturally to data due to its non-rivalrous nature, whereby multiple buyers can simultaneously benefit from the same dataset. We therefore introduce a new notion of equilibrium for data pricing based on Nash equilibrium and study it in settings where data may be

Verbatim excerpt from the primary source abstract: "On the technical front, we develop a novel proof technique based on systematically reducing the space of candidate equilibria through the graph-of-deviations, which may be of independent interest."

## Sources

- [How to Price Data: A Market Equilibrium Based Approach (arXiv:2612.38478)](https://arxiv.org/abs/2612.38478)
