# A17 · Outcome tails and distributional effects

Bin Huang ([@benny108](https://github.com/benny108), [ORCID](https://orcid.org/0009-0003-6759-8393)). AI assistance from OpenAI Codex for derivation, Lean and editing.

[Boundless Research, CS-H-CI-0085](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0085.json) asks whether finite (2+ε) moments force a quarter-power rate and whether symmetric statistics avoid it. The entry leaves the observation design and loss unspecified. This submission proposes the following fixed-confidence formulation for review.

## Experiment and loss

An arm supplies n observations from an identified potential-outcome law, marginally or within a prespecified stratum. Each coordinate has the same CDF. At each threshold the indicators are pairwise independent within an arm. Dependence between arms is allowed. The targets are the difference of CDFs at a fixed threshold and the difference of lower quantiles at the same interior level τ. The statistic named med takes the first order statistic whose cumulative count reaches nτ. It is invariant under permutations, including with ties.

Compare radii at failure probability 1/10. Upper failure probabilities are at most 1/16 and lower probabilities at least 1/8. The upper results allow every real outcome law. The lower witnesses take values in [0,1], hence belong even to a class with (2+ε) absolute moment at most one. Together these cover the moment class without imposing a tail index. No claim concerns a class that requires infinite higher moments.

## Seven clauses in declaration order

1. Permuting observations preserves the empirical quantile.
2. The empirical CDF contrast has error at most 8/√n except with probability at most 1/32.
3. Write m = min(τ,1−τ). For k in {1,2}, require F(x−h) ≤ τ−hᵏ/4 and F(x+h) ≥ τ+hᵏ/4 whenever 0 < h and hᵏ/4 ≤ m. This pins the lower quantile at x. If 4/√n ≤ m, the contrast radius is 2(16/√n)^(1/k).
4. Put u = m/(4√n) and d = (4u)^(1/k). The treated law puts mass τ±u at zero and the rest at d. Controls are zero. Both alternatives satisfy the same growth condition. Every estimator fails at radius d/4 on at least one. This includes symmetric estimators.
5. Removing growth allows d = 1 for every n. No vanishing uniform quantile radius follows from moments alone.
6. At threshold zero the same binary experiment with d = 1 gives a CDF contrast lower radius u/2. Fixing τ = 1/2 gives a universal constant.
7. For conditional targets with no lower bound on stratum mass p, even observing both potential outcomes and membership on every draw cannot ensure consistency uniformly. In the target stratum the outcomes are (d,0) with d either zero or one. Elsewhere they are (0,0). When np ≤ 1/4, missing the stratum has probability at least 3/4. Both estimands differ by one across worlds. Each conditional point mass satisfies both growth conditions.

Thus local CDF growth can cause a quarter-power rate even for bounded outcomes. In contrast to A16's finite-support squared loss, A17 uses arbitrary real outcomes, explicit local growth and a conditional sampling obstruction. The conditional clause does not specify a regression class or derive a rate for estimated propensities, tail means or learned nuisance functions.

## Related work

[Kallus and Oprescu (2023)](https://proceedings.mlr.press/v206/kallus23a.html) study learning conditional distributional effects with nuisance estimation. [Sharipov and Wendler (2013)](https://arxiv.org/abs/1204.5633) analyze nonnormal quantile limits under nonlinear local CDF behavior. The finite-sample formulation here separates the role of local growth from outcome moments and subgroup frequency.
