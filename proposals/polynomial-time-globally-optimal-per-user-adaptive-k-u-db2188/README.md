# Polynomial-Time Globally Optimal Per-User Adaptive-K Utility Threshold Calibration Under Risk Constraints

## Question

Resolve the open problem **Polynomial-Time Globally Optimal Per-User Adaptive-K Utility Threshold Calibration Under Risk Constraints** in Information Retrieval and Recommender Systems — Adaptive-K Prediction Sets. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch755D4D6.Domain5.DB2188_OptimalAdaptiveKThresholdCalibration` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2188` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Nitin Bisht, Linjiang Guo, Guandong Xu (2026-12-28), arXiv:2612.45122v1 [cs.IR], Guaranteed Adaptive-K in Recommendations (https://arxiv.org/abs/2612.45122) in Information Retrieval and Recommender Systems — Adaptive-K Prediction Sets.

Background from the primary source abstract: Recommender systems (RS) are crucial in offering personalized suggestions tailored to user preferences. While conventionally, Top-K recommendation approach is widely adopted to constitute a recommendation list, its reliance on fixed recommendation sizes overlooks the diverse needs of users, leading to some relevant items not being recommended or vice versa. While recent work has made progress, they determine K by searching over all possible recommendation sizes for each user during inference. In real-world scenarios, with large datasets and numerous users with diverse and extensive preferences, this process becomes computationally impractical

Verbatim excerpt from the primary source abstract: "Extensive experiments on multiple datasets demonstrate that K-Adapt framework outperforms baseline methods in both performance and time efficiency, offering a guaranteed solution to fixed Top-K challenges."

## Sources

- [Guaranteed Adaptive-K in Recommendations (arXiv:2612.45122)](https://arxiv.org/abs/2612.45122)
