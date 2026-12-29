# CS-J-FAIR-0003 · Identification in finite response models

[Fair OP-A8](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0003.json)
asks which causal fairness quantities observational data determine under
different structural assumptions. This proposal covers numerical queries
on finite response types. It leaves general infinite response spaces open.

Each type fixes potential responses. Structural restrictions determine
the set K of laws on types. The observation map sends p to M p, where
rows of M specify observable events or moments given a type. Identification
means equality of the query across every pair in K with equal observations.
Intersecting K with a fixed observation fiber gives the pointwise version.

## Four clauses

1. For r fixed features, take the antisymmetric outer products of feature
   vectors over all compatible pairs. At most r² such matrices span their
   image. A single spanning set tests all ratios of feature combinations
   with nonvanishing denominator by contraction with the coefficient
   vectors. This includes nonconvex K. Finding generators can itself
   require solving constrained feasibility problems.
2. For convex K and numerator and denominator of line degrees a and d,
   a frame of compatible pairs yields an interpolation grid of feasible
   comparisons. Clearing denominators gives degree at most a+d in each
   coordinate. Expected type scores have line degree at most one.
3. With independent assignment and both arms observed, the data give the
   two binary response marginals. Allow arbitrary mixtures over a specified
   subset of the four types. A score expectation is identified iff a type
   is excluded or the diagonal sum equals the off-diagonal sum. In particular
   the probability of a change in decision requires a type exclusion.
4. With independent assignment, observed mediator laws and a binary
   response table independent of the mediator disturbances, allow any
   law of the table. The nested mean using responses from arm a and
   mediator weights from b is identified iff every mediator value with
   positive mass under b has positive mass under a.

The Lean statement starts at the induced observation models. Deriving
those models from causal assumptions and computing a spanning set are
separate steps. Identification of a threshold decision can be weaker.

## Sources and credit

- Zhang, Tian and Bareinboim, [Partial Counterfactual Identification from Observational and Experimental Data](https://proceedings.mlr.press/v162/zhang22ab.html).
- Plečko and Bareinboim, [Causal Fairness Analysis](https://arxiv.org/abs/2207.11385).

Bin Huang (@benny108), assisted by OpenAI Codex in formulation, Lean
implementation, verification and preparation of the submission.
