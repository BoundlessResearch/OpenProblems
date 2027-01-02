# Identifiability and Minimax Scale-Recovery Limits for Zero-Shot Monocular Metric Depth Estimation

## Question

Jiang et al. (arXiv:2611.20518v2, Dec 2026) evaluate 12 zero-shot monocular metric depth models across 7 everyday-scene benchmarks and decompose per-image errors into scale-aligned structural error and global alignment-scale error, showing that in 79.3 percent of severe failures the 3D scene structure is intact while global metric scale is misestimated by factors of 1.3x to 5.1x, with even ViT-H+ models given ground-truth camera intrinsics failing on 5.1 percent of images due to shared scale-ambiguous scenes. Establish an exact geometric and statistical identifiability characterization for single-view metric scale recovery: given known camera intrinsics $K$ and a prior distribution $P(S)$ over 3D scenes with semantic object-size cues and perspective/surface-normal constraints, derive sharp information-theoretic lower bounds on the irreducible scale-failure probability $\Pr(|\log(\hat{s}/s^*)| > \tau)$ for any monocular estimator, and characterize necessary and sufficient scene-cue conditions under which metric scale becomes minimax-recoverable within factor $1.25$.

## Known

Separating projective 3D structure recovery from absolute metric scale identifiability underpins embodied robotics, autonomous navigation, and physically grounded scientific scene reconstruction.

As stated in the primary source: "The open problem is therefore mainly recovering scale, not structure."

## Sources

- [What the Averages Hide: Monocular Metric Depth Models Still Fail in Everyday Scenes, Mostly on Scale (arXiv:2611.20518)](https://arxiv.org/abs/2611.20518)
