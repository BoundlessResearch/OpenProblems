# CS-H-CI-0089 · Joint error rates for paired text interventions

Bin Huang (@benny108), assisted by OpenAI Codex in the mathematical design, Lean statement and verification. Proposed formalization of [Boundless Research C11](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0089.json). The catalogue asks for a joint rate without fixing an observation model. This version makes the validation experiment explicit.

## Estimand and observations

A context has two intervention texts, such as two edits of the same passage intended to change one feature while preserving the subject matter. Each text has a true feature coordinate and a learned one. The true background coordinate is common to the two texts, as is its estimate. The bounded context-specific response surface evaluates the outcome at any feature and background pair. Its change is bounded by the sum of absolute changes in those coordinates. This fixes the units of representation error. The estimand is the finite-population mean difference of the two potential outcomes evaluated at the true coordinates. The design assumes both edits can be evaluated. It does not infer an unobserved arm from observational assignment.

The public panel contains strings, learned maps and machine annotations. An annotation can be biased even for the intervention rendered at the learned coordinates. A reviewer can check that outcome for both arms. A joint validation additionally checks the true coordinates and the outcomes of both intended interventions. This distinction matters when the generated edit misses the intended feature. One audit covers one context. A policy can stop early, repeat an index or choose the next context using previous replies. The seed is drawn before replies and may encode an entire random sample order.

## Joint target

Let G, H and A be total absolute error budgets for the feature, background and machine annotation, respectively. Feature and annotation bounds hold separately in each arm. No stochastic independence is assumed. Define

    R(b) = (b/n)² (1 − m/n) / (1 + m b/n).

The proposed rates for worst-case mean squared error are R(G+H+A) under joint validation and ((G+H)/n)² + R(A) under annotation validation. A single pair of constants must work for every allowed budget. The lower quantifier covers adaptive randomized policies. The risk averages over their randomization with the population fixed. A census eliminates joint error, while even perfect checking of rendered outcomes may leave representation bias. With no audits the rate recovers the squared scale of the catalogue's additive perturbation bound.

For example, with true feature values 0 and 1, learned features equal to truth and learned background zero, the response surface f(x,y)=xy gives zero rendered outcomes. Changing the hidden background from zero to one on H contexts changes the target by H/n without changing any annotation-only reply. This illustrates why annotation validation and joint validation have different targets for estimation accuracy.

The bounds are proposed minimax statements. A possible upper-bound route combines an uncorrected contrast and a sample correction for residuals. A lower bound must handle data-dependent audit choices. [Earlier restricted analysis](https://github.com/benny108/OpenProblems/tree/bcc0ec9cf3232d47b9185fa958c6b5229eb53b75/research/CS-H-CI-0089) concerns binary complementary outcomes and bit errors. It does not prove this statement.

## Sources and scope

- [Boundless Research, CS-H-CI-0089](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0089.json), especially the joint-rate question and the summary of §18.2. The scalar response model, finite budgets and two audit designs are explicit modeling choices. No claim of equivalence to a full observational DML theorem is made.
- [Causal Inference with Generative Artificial Intelligence](https://arxiv.org/abs/2410.00903) motivates separating the text feature of interest and background information.
- [Using Imperfect Surrogates for Downstream Inference](https://arxiv.org/abs/2306.04746) motivates gold validation of biased machine labels.

Boundless Research (contact email: boundlessresearchteam@gmail.com) is credited for the catalogue question. See the [repository licence](https://github.com/BoundlessResearch/OpenProblems/blob/main/LICENSE).
