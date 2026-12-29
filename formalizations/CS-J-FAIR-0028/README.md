# Fair OP-D3 · Power of anytime audits for paired group scores

Bin Huang (@benny108), assisted by OpenAI Codex in modeling, derivation, Lean formalization and writing.

[CS-J-FAIR-0028](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0028.json) asks for tight power and minimum sample size for a distribution-free, anytime-valid audit of a fairness metric. This proposal specifies the sampling protocol, metric, null and power criterion, which the question leaves open.

## Observations and hypotheses

At each round a matched pair yields scores A and B in [0,1]. For example, two versions of the same prompt can be evaluated for response quality, changing a group reference. The metric is the directional difference of conditional means. The direction is fixed before sampling. A natural null for positive disparity has p = 1/2. More generally, the conditional mean of Z = (1+A−B)/2 given previous pairs is at most p under the null and at least q under the alternative. Both profiles may vary deterministically with time and q ≥ p coordinatewise. The original gap thresholds are 2p−1 and 2q−1. The model includes independent pairs and permits dependence within and across pairs. It requires conditional bounds, which are stronger than unconditional mean bounds under serial dependence.

One observation is one pair. The most recent pair is coordinate zero. In the recursive definition of `law`, the one-step integral compares (1−Z)f + Zg to the same mixture at the specified rate under the previous marginal for every Borel 0 ≤ f ≤ g ≤ 1. Setting f = g to an event indicator forces the correct marginal. Taking f = 0 and g an event indicator gives the conditional bound. Conversely the conditional bound applied to g−f yields the displayed inequalities.

## Exact benchmark

A cumulative rule rejects by time n when an independent uniform seed lies below the value for the observed history. Using the same seed at every look realizes the nested decisions in `valid`. The rule sees both raw scores. The data law is external to the private randomization. Time zero permits a randomized decision before any samples arrive. The size bound holds for every prefix and therefore for ever rejecting by continuity from below.

* `attainable ↔ binary` addresses joint power. One rule must meet every requested deadline and alternative. The binary problem uses only independent bits with probabilities p or q. For finitely many deadlines and alternatives this is a linear feasibility problem on a finite binary tree. Retain the last decision forever.
* `deadline ↔ finiteTest` is the exact single-deadline test. At n, assign one variable in [0,1] per word of length n. Its weighted sum at p must be at most α, its weighted sum at q at least β. Thus the first feasible n is precisely the minimum number of pairs. If the set is empty no finite deadline works. Here β denotes power. There is no asymptotic approximation.

The binary benchmark contains no unknown specimen distribution and no coordinatewise monotonicity constraint. A proof must show both that no arbitrary Borel audit can do better and that a single binary rule can be implemented against all allowed dependent laws. A null-weighted pooling operation on inverted bit pairs preserves size, improves power simultaneously and preserves time nesting. Multilinear interpolation then lifts the ordered rule to paired scores. Opposite endpoint pairs attain the converse.

## Context and scope

[Chugg et al.](https://papers.neurips.cc/paper_files/paper/2023/hash/1338c277525011f20166cf740952bb47-Abstract-Conference.html) develop sequential fairness audits. [Schlag](https://homepage.univie.ac.at/karl.schlag/research/statistics/MinimaxRisk.pdf) studies binary reductions for bounded means, including matched pairs. [Singh et al.](https://arxiv.org/abs/2312.04745) discuss sample size for group disparity. The focus here is simultaneous deadline power under conditional-mean restrictions. Independent two-sample allocation, absolute gaps, time-uniform expected stopping-time optimization and a universal audit that is best at every deadline are outside this statement.
