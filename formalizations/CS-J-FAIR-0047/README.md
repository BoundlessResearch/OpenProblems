# Group error rates in paired-feature anomaly detection

[Fair OP-A10](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0047.json)
asks for a statistical bound in imbalanced groups. We use per-group
false positive and false negative caps. This measures the ability to
detect anomalies while protecting every group from false alarms.
[Wu et al.](https://arxiv.org/abs/2409.10951) motivate the imbalance
problem. We study a normal-only statistical model without assuming a
particular representation learning procedure.

## Observations

A finite cell k labels a context with two observable variants. For
example a text convention could require one of two tags for each
template and language. The unknown normal variant is a bit θ(k).
An anomaly in the same cell carries the opposite bit. No relation
between the bits of different cells is promised.

For each of n independent normal examples, draw group g with
probability π(g) and cell k with conditional probability a(g,k).
The learner observes the cell and normal bit. Group can be encoded
in the cell if it is available at prediction time. Shared cells allow
transfer. The test cell laws for normal and anomalous observations
in group g are a(g,·) and b(g,·), respectively.

The decision is a probability of flagging the test observation.
The caps apply separately to each group in expectation over training
samples and randomization, for every possible normal bit assignment.
The design distributions are parameters available when choosing the
rule. There are no anomalous training examples.

## Sharp sample-size dependence

Let w(k) be the training mixture and U(k) = (1-w(k))^n. The first
equivalence gives a linear test for arbitrary group budgets. Allocate
an amount x(k) between 0 and U(k) to false alarms and the remainder to
misses. Average these two amounts with the corresponding test laws.
The proof pairs assignments differing at one cell, averages over
assignments and constructs a detector matching any feasible allocation.

If a = b and caps α and β are common across groups, feasibility is
equivalent to every group's expected missing mass being at most α+β.
For disjoint groups with m(g) equiprobable cells, group g contributes
(1-π(g)/m(g))^n. The model includes imbalanced group frequencies,
zero exposure, and the empty sample. It does not assert this rate for
noisy cells or arbitrary anomaly distributions outside the model.

Bin Huang (@benny108). OpenAI Codex assisted with mathematical
derivation, Lean implementation, verification and writing.
