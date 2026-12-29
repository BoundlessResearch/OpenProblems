# Online and batch regret under a fixed group parity constraint

[Fair OP-E2](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0045.json)
leaves the loss, feedback, comparator and fairness metric unspecified.
This formulation fixes a full-information binary prediction game. An
application is deciding which groups of documents to send for review
before seeing the relevance rates for the next block of texts.

## Shared decision problem

* The finite group set is nonempty. The weights w are nonnegative and sum
  to one. A block y gives one positive label rate in [0,1] per group. Binary
  outcomes are included. All rates are revealed after each online decision.
* A randomized decision q assigns each group a positive prediction
  probability. Every ordered difference q(i) - q(j) is at most d. The same
  d in [0,1] and the same feasible set apply to the learner and comparator.
  This is demographic parity of probabilities, measured at each decision.
* Group error is y + q(1-2y). Subtracting losses cancels the first term,
  leaving the comparator's weighted gain minus the learner's gain with
  signed signal 2y-1. The comparator is one fixed fair vector.

## Information and normalization

In secure the learner chooses its vector before the next adversarial
block. The recursion keeps cumulative signed labels and the remaining
budget including accumulated learner gain. At horizon zero that budget
must cover every fixed fair comparator. Starting with n times b tests
an average regret budget b.

In batch one function of the full sample must work for every finite
joint law, including arbitrary dependence between groups. The iid
recursion draws n independent blocks with replacement. The prediction
on a fresh block is evaluated in expectation over training samples and
population labels. Linearity permits taking the expected decision first.
Any rule on valid samples extends to invalid lists by predicting zero.

## Exact comparison

The online threshold is walk(n,0)/n, the expected positive part of a
symmetric random walk divided by n. The batch threshold is the supremum
of the scalar majority errors in risks(n), weighted by the signal size.
OpenProblem gives both equivalences and the least additive increase
turning every achievable batch budget into an achievable online budget.
The gap concerns the two information protocols under the same constraint.
It need not equal the penalty from imposing fairness on an online rule.

The scalar components are related to [Cover's sequential prediction
result](https://isl.stanford.edu/~cover/papers/paper3.pdf) and the
[symmetric voting analysis of Kontorovich and Pinelis](https://arxiv.org/abs/1606.08920).
The group reduction combines one pooled decision with groupwise decisions.
Perfectly correlated labels provide both matching lower bounds. The model
does not assume a particular text encoder and does not cover bandit
feedback, equalized odds or group arrivals with unknown weights.

Bin Huang (@benny108). OpenAI Codex assisted with the mathematical
derivation, formalization, validation and writing.
