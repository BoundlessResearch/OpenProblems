# A finite-sample lower bound for sharp and fuzzy regression discontinuity

Bin Huang (@benny108) · ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

[Boundless Research CS-H-CI-0084](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0084.json) asks for a rate lower bound. [Armstrong and Kolesár](https://arxiv.org/abs/1511.06028) provide background on optimal inference in regression models. We do not claim priority for the rate.

For n positive and fixed real scores, let h = n^(-1/5). Require at most 2nh scores in [0,h). Each observation consists of treatment and outcome indicators, independent across subjects conditional on the design. Take-up is zero to the left and d to the right (including zero), with 0 < d ≤ 1. The target is the ratio of the jump in conditional outcome mean to the jump in treatment probability. Both means have one-sided first-order Taylor remainders bounded by one quarter of squared distance. This covers sharp assignment at d=1 and one-sided fuzzy assignment at d<1.

For every estimator, the proposed statement requires a normalized joint law with mean squared error at least n^(-4/5)/128. The two alternatives have control success probability 1/2. Treated success on the right is either 1/2 or 1/2 + max(h−x,0)²/4. The ratio gap is h²/4. Product affinity is at least 3/4 because the sum of affinity losses is at most the local count times h⁴/8. The two-point risk inequality gives the bound. The construction also permits a causal interpretation by assigning latent compliers independently of potential outcomes with probability d and extending the treated mean continuously across the cutoff.

This is a rate lower bound for fixed designs, without a claim of sharp constant or optimal dependence on a weak first stage. The squared hinge has a Lipschitz derivative and need not be twice differentiable at h. The formal target includes both one-sided limits, the Wald ratio and the finite-sample inequality. This submission requests statement review only.
