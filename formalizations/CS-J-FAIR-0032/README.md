# CS-J-FAIR-0032 · Robust opinion alignment under shared decoder routing

Bin Huang (@benny108). OpenAI Codex assisted with modelling, derivation, writing and Lean checks.

[Catalogue OP-D1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0032.json) asks for a fairness definition and guarantees beyond dataset measurement. [Santurkar et al., ICML 2023](https://proceedings.mlr.press/v202/santurkar23a.html) motivate studying alignment between language model responses and demographic opinion distributions. The deployment game, missing-answer model and sharpness question below are proposed here.

## Deployment and fairness

An operator has m frozen autoregressive decoders. For each response the operator samples one decoder from a single distribution fixed before seeing either the question or the protected group. The selected model conditions on the prompt and its generated prefix. A fixed question-specific rubric maps the completed token sequence to an ordered answer in 0 through k. The binary vocabulary, fixed horizon and rational conditional probabilities make every answer probability exactly computable. The same decoder can generate different answers to different questions. The operator cannot independently select a response distribution for each prompt.

For each group and question the audit records a list of observed ordinal answers, the number missing and a tolerance in answer-scale units. The target is the full finite population of that cell, including nonrespondents. Each missing answer can take any category. There is no random missingness assumption. The guarantee concerns those populations and questions, with no extrapolation to unseen prompts or future populations.

Measure discrepancy by Wasserstein-1 on the unit-spaced scale, the sum of absolute CDF differences over the k nonterminal cuts. Minimize the largest discrepancy minus the applicable cell tolerance over all groups, questions and completions. A nonpositive optimum means all requirements are attainable simultaneously. A negative optimum records slack.

## What the theorem must establish

1. Produce an optimal rational shared router and a matching lower certificate supported on at most m challenges, independently of how many groups, prompts and missing-answer patterns there are. A challenge selects one cell, one common completion category and a sign at each cut. Its score is linear in routing probabilities. A certificate lower-bounds every pure decoder in expectation, hence every shared router. Repeated challenges and zero weights allow padding to m slots.
2. Establish sharpness even for one group, binary answers, deterministic one-token models and complete data. Each prompt can be matched exactly by a suitable decoder. The best shared router nevertheless incurs error 1−1/m, uniquely requires uniform weights, and no certificate with fewer than m slots can attain that value.

## Derivation to verify

For a fixed cell and completion, maximize the signed CDF sum over signs to recover the distance. For fixed signs, each missing answer contributes the same function of its category divided by the fixed population size. Repeating a maximizing category therefore suffices, even when the original completion was heterogeneous. Which category is worst depends on the chosen signs. For the resulting finite matrix game, consider the dual polyhedron in challenge weights and the guaranteed value. At a vertex with s positive weights the normalization removes one degree of freedom and the value adds one. At least s independent decoder inequalities must be tight, so s ≤ m. Rational data permit rational optimal vertices.

For sharpness use distinct prompts and a model for each prompt. Model i emits the target answer on prompt i and the opposite answer elsewhere. A router with weights w has error 1−w(j) on prompt j. In a certificate with s positive slots one slot has mass at least 1/s. The corresponding prompt's matching decoder receives zero there and at most one elsewhere. This bounds the certificate value by 1−1/s. Uniform adverse prompts with the maximizing sign attain the bound for s=m. This construction isolates the cost of fixing the routing distribution before seeing the prompt.

These are proof obligations for statement review. No claim is made that a particular trained model meets the tolerances.
