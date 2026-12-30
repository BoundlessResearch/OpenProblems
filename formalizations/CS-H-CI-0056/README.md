# Estimand drift, efficiency and coverage under trimming

Bin Huang · ORCID 0009-0003-6759-8393 · OpenAI Codex assisted.

[Boundless Research A13](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0056.json) asks for a joint characterization. Let p denote original stratum masses and q fixed reweighted masses, each summing to one. Assume finite strata with effects y bounded in absolute value by one, estimated without bias with diagonal covariance v. We condition on the design. Outcome-dependent trimming and errors from fitting the design on the outcome sample are outside this model.

**Drift.** The exact largest absolute change in target is B(q)=Σ|q−p|, attained by the signs of q−p. Keeping a fixed subset of mass m>0 and renormalizing gives B=2(1−m). The original-target mean squared error equals V(q) plus squared drift at the actual y, with V(q)=Σ vᵢqᵢ².

**Efficiency.** For positive variances and penalty L≥0 choose a≥0 so that qᵢ is pᵢ clipped to [a/vᵢ,(a+L)/vᵢ] and sums to one. Such a value exists by continuity. Every normalized competitor r satisfies

    V(r)+L B(r) ≥ V(q)+L B(q)+V(r−q).

Thus q uniquely minimizes variance among weights with no larger worst drift. At L=0 this gives inverse variance weighting. When vᵢpᵢeᵢ(1−eᵢ)=s for interior propensities e, the overlap weights of [Li, Morgan and Zaslavsky](https://arxiv.org/abs/1404.1785) give V(r)=s/m+V(r−q), where m is total unnormalized overlap mass.

**Inference.** With finite sampling law, for any t>0 an interval centered on the weighted estimate with radius B(q)+t misses the original target with probability at most V(q)/t². Conversely one admissible effect vector forces every radius at most B(q)−t to miss with probability at least 1−V(q)/t². Both statements follow from the exact second moment and the triangle inequality. These bounds do not assert an optimal confidence radius.
