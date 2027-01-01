# C1 · Adaptive doubly robust confidence sequences

Bin Huang ([@benny108](https://github.com/benny108), [ORCID](https://orcid.org/0009-0003-6759-8393)). OpenAI Codex assisted with derivation, implementation and writing.

[CS-H-CI-0019](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0019.json) asks for a nonasymptotic construction combining adaptive assignment, double robustness and anytime inference. The catalogue records a proposed approach in UPPER-BOUNDS-v1.4, §17.7, Theorem 59. This submission gives a concrete mathematical target for review. Related work includes [anytime DML](https://arxiv.org/abs/2408.09598) and [anytime off-policy inference](https://arxiv.org/abs/2210.10768). No priority claim is made.

## Model and timing

A state may contain the entire past. Each turn draws a context from a history-dependent mass function, then a branch carrying assignment A and outcome Y. Both are bounded in [0,1], including binary treatment. In the binary case p is the assignment probability, and b and c are the arm means. The three conditional moment equations encode this without division. For causal interpretation assume consistency, conditional exchangeability and positive support. The branching sets are arbitrary finite types. There is no restriction on the number of rounds or states.

Before observing the branch, choose q and predictions u,v using the state and context. Either q=p or both predictions are correct, with the valid alternative allowed to change. Approximate nuisance consistency alone is outside this exact claim. The context-averaged contrast t stays fixed across histories even though context-specific effects can vary.

## Four clauses of OpenProblem

1. Multiply two initial unit wealths by 1 plus and minus the increment. At the conditional contrast b−c the unscaled score has drift (p−q)((1−q)(b−u)+q(c−v)). Equalizing s q(1−q) across contexts makes the averaged increment fair at t. The recursion cross stops when either wealth reaches 40. The target bounds this probability by 1/20 for every horizon. The events increase with the horizon, yielding the same bound over all finite stopping times.
2. On a realized prefix write the increment as a−rt. Choose v at least its square, for example (|a|+r)². If both products stay below 40 the interval with center sum(a)/sum(r) and radius (4+2 sum(v))/sum(r) contains t. Intersect successive intervals with [-1,1]. Until the denominator is positive use the full range. The deterministic inversion uses the lower bound log(1+z) ≥ z−2z² for |z| ≤ 1/2.
3. Before the context draw pick h positive and at most every planned q(1−q). Increase H by h² and take the smallest power of two D at least one covering the square root of the updated H. Use r=h²/D and s=r/[q(1−q)]. The step clause verifies stake feasibility and the Run update. R accumulates rates and V accumulates squared envelopes. This allows arbitrarily small positive planned probabilities.
4. If H diverges the explicit threshold gives vanishing half-width. The proof charges each cost to a logarithmic increment. Fast loss of overlap can prevent divergence. No unconditional shrinkage is asserted.

For example, two equally likely contexts with effects +1 and −1 have marginal target zero. With q equal to 1/2 and 1/10 respectively, a common stake would give the two effects different weights. The update above equalizes them. A second admissible stream uses q=p=1/(2+n) at round n with arbitrary bounded predictions. Crossing validity persists even if the sufficient shrinkage condition fails.

[Reference implementation and supporting derivations](https://github.com/benny108/OpenProblems/tree/281bf2e5be8c2d90400732f5f30b3962e48b3c09/research/CS-H-CI-0019) are separate from this statement submission.
