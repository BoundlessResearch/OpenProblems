# CS-J-FAIR-0032 · Learning a shared language-model router for the worst-served group

Bin Huang (@benny108), with OpenAI Codex assistance in modelling, drafting and Lean checks.

[OP-D1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0032.json) asks for guarantees beyond dataset measurement. [Santurkar et al.](https://proceedings.mlr.press/v202/santurkar23a.html) motivate comparing language-model answer distributions with demographic opinion distributions. We propose a minimax learning question about future prompts and survey panels. The rate below is a conjecture for this model.

## Information and decisions

A known menu contains m autoregressive models. Each generates a fixed number of binary tokens using the entire prompt and prefix. A common rubric maps completions to ordinal categories 0 through k. Deployment samples one model per response from the learned distribution before seeing the prompt or group. This models a group-blind service with fixed routing proportions. The models themselves see the prompt.

An audit supplies n independent records per group, independently across g groups. A record consists of a text prompt, observed ordinal responses and a count of nonrespondents. The record is the sampling unit. Responses within it need not be independent. The learner sees sampled records with their group labels. It knows the library, sample size and shift budget. It does not receive the population support, sampling weights or deployment weights.

Each group has its own unknown source and future laws on a finite record space of arbitrary size. Zero source weights permit entirely unseen prompts under deployment. Total variation between those laws is at most δ per group. The support size is quantified after the learner. The common index set can represent unequal supports by padding with zero weights. Rational probabilities make the experiment and expectation exact.

## Guarantee and sharpness

For each record use the worst normalized Wasserstein-1 distance across all completions of the missing responses, with unit spacing divided by k. The first obligation justifies computing that maximum by trying a shared category for all missing responses. Each such completion is admissible. Average this loss under each group's future law and take the largest group risk. This order protects the worst group before averaging over possible training sets.

Compare expected deployment risk with the best shared mixture for the actual future populations. The proposed squared expected excess rate is

    min(1, δ² + (floor(log₂ m) + floor(log₂ g))/n).

The square is outside the expectation. The upper bound compares against every fixed mixture with the positive part taken before squaring. The lower bound must exhibit a competing mixture that beats the learner. Both constants must be independent of horizon, answer granularity, population support and response counts. The comparison concerns learnability within a fixed policy class. A low excess need not imply low absolute disagreement.

## Why the group term needs its own lower bound

The last obligation fixes two decoders, a single common prompt, no distribution shift, no missingness and two possible survey records. Each record contains one endpoint response. The group probabilities of those endpoints are unknown. Even here, the conjecture requires a penalty growing with the number of groups. A candidate hard family contrasts a common weak preference with a single unknown group preferring the opposite endpoint. The learner must balance the harm to that group against the others. The two lower bounds require stochastic three-token generation with strictly history-dependent second-token probabilities. The rubric uses agreement of the first two tokens and reserves the middle category for a third-token event.

For the upper bound, a possible route is uniform control of the population objective over mixtures. The normalized CDF loss is Lipschitz in the vector of cut probabilities with Euclidean constant at most 1/√k, including after maximizing over completions. [Maurer's vector contraction inequality](https://arxiv.org/abs/1605.00251) suggests how to avoid a dependence on the number of cuts. Matching the library and shift terms under the specified decoder restrictions is a separate obligation. These are proposed research directions, with no claim that the cited papers establish this conjecture.
