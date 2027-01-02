# Improving a conditional tree verifier by exchanging target paths

Bin Huang (ORCID 0009-0003-6759-8393), assisted by OpenAI Codex.
[CS-A-ARCH-0028](https://boundlessresearch.github.io/OpenProblems/data/p/CS-A-ARCH-0028.json)
uses the mixed Greedy law of [UniVer, Appendix C](https://arxiv.org/abs/2605.04543v2).
The numerical optimum and gap are from that paper. Here we give an exchange
procedure and a general batch guarantee.

## Exact two-tree correction

Measure masses in hundredths. The two b-trees of Appendix C have rows
T1 = (a:15, ba:1, bb:1, bc:8) and T2 = (a:15, bc:10).
Here a denotes the whole cylinder. Its suffix follows the target law.
The c-trees are left untouched. Transfer 8 units of bc from T1 to T2
and 8 units of a in reverse. Both tree masses and every path mass stay
fixed. Only bc gains one accepted token. The expectation rises from
33/25 to 7/5, the upper bound since a stops after one token and all
other paths stop by two. This is an explicit reassignment realizing the
paper's optimum. It needs no extra target queries at verification time:
route T1 to a, ba, bb with weights 23,1,1 and T2 to a, bc with weights
7,18. Use the source conditional verifier for c-trees. The table is
specific to the given probabilities. For a full path after a, query p(.|a)
only when that suffix is requested.

## General random-slot construction

At one fixed context, place the actual mixed Greedy tree in an independent
uniform slot of M rows. Draw M-1 independent trees from exactly the same
law. Run the lossless baseline independently on every tree, including
the real one. Extend each baseline output to a target trajectory of
horizon H, following the baseline's residual rule at rejection and the
target conditionals thereafter. Maximize the sum of accepted lengths by
permuting the M trajectories among the trees. Break ties independently
of the hidden slot. Return its assigned trajectory and stop acceptance
at its first missing prefix.

The completed pairs are iid, so even given them the hidden slot is uniform.
A permutation preserves the entire empirical path law, hence the target
law and every prefix marginal after averaging. Identity is feasible, so
each batch weakly improves on baseline total reward. A strict improvement
occurs whenever a profitable swap has positive probability.

## Comparison with global optimum

For analysis, draw an optimal reference path for each tree independently
conditional on that tree. The baseline and reference sequences each have
iid target marginals but can be correlated within a row. Group paths by
their vector of rewards on all positive-mass trees. Write p_j for the
probability of each class and K for the number of positive classes.
The count difference in class j has mean zero and variance at most 2M p_j:
each row contributes a difference of two indicators whose product is
nonnegative. Keep as many reference classes in place as possible by
permuting baseline paths. At most half the sum of absolute count
differences must change class, each losing at most H. Thus optimal
assignment loses in expectation at most

    H / sqrt(2M) * sum_j sqrt(p_j) ≤ H sqrt(K/(2M))

per row against global OT, by Cauchy–Schwarz. K is bounded by one plus
the number of distinct nonempty nodes across the support: the deepest
prefix in that union determines all rewards. No support enumeration is
required to run the algorithm. K can be large, so this is a convergence
guarantee, not a uniform practical latency claim.

## Access and cost

Query baseline target distributions at its usual draft prefixes in each
row. After the first rejection or leaf, extend the emitted sequence only
while it remains a prefix in the union of sampled trees and depth is below
H. Query the target conditional at each such emitted prefix, caching by
prefix across rows. Once outside the union no assignment score depends
on the remaining suffix. Defer it until the winning path is selected,
then draw from the target conditional at each missing suffix prefix if
full output is required. This is equivalent to integrating out unused
suffix randomness. With S nodes per tree this requires at most MS
distinct union queries plus H deferred calls. No target queries over
the full support of possible trees are required.

Trie traversal costs O(M²H) for the reward matrix. Standard dense assignment
costs O(M³) time and O(M²) space. For M=2 one comparison suffices.
The small-instance reference in exchange.py instead uses subset dynamic
programming and materialized prefixes. Run python3 exchange.py to verify
the rectangle, both marginals, and 2,401 four-path assignment instances
against exhaustive permutations. This code is a combinatorial oracle,
not a model benchmark.

## Formal scope

Exchange.improve proves preservation of both marginals and weak improvement
for every positive batch size and any lossless baseline. Exchange.strictGain
proves strict improvement when one positive-support batch admits a
profitable permutation. Exchange.certificate instantiates the reserve
contract with a posteriori slack from any additive upper cover of the
tree-path reward matrix. This slack may be loose. The numerical example, baseline implementation and access costs remain
outside the Lean proof.

Exchange.converge glues the baseline and any comparator over the same
tree, explicitly handling zero-mass trees. Exchange.discrepancy aligns
classes by a permutation minimizing mismatches. Exchange.fluctuations
uses the second moment of the indicator differences and the inequality
|z| ≤ t z² + 1/(4t). The resulting gap for any positive rational t is
H/(2M) times (2Mt + K/(4t)). Here K is the size of the chosen finite
label alphabet, possibly including unused labels. Exchange.fromPlan chooses
t = ε/(2(H+1)) and proves the imported NearOptimalGlobalCoupling
contract whenever M > 0 and 2Mε² ≥ K(H+1)². Labels may always be
the paths themselves, or equivalence classes with identical rewards.
They are only used in analysis. No label computation is required by
the assignment rule. The baseline is a lossless input coupling, so
the theorem applies to the mixed Greedy setting without changing its
law. Lean uses a maximizing permutation by choice. It does not certify
runtime or the implementation of the underlying conditional verifier.

[Reference code](https://github.com/benny108/OpenProblems/tree/46f5f2bbb09c0f18756be583ca8ecc4e64c4ec8e/research/CS-A-ARCH-0028)

## Closed target

BR.solution quantifies the dimensions, valid trees, target and tree laws
and positive rational tolerance. Exchange.totalPath proves normalization
by summing over the last token. This permits independent initialization
without a supplied coupling. Identity labels and a rounded-up batch size
give an existential witness. The full-path bound may be exponential.
This result covers the imported objective, with no restricted-query claim.
