# LLM-1 · Separating three contributions to causal QA accuracy

Bin Huang (@benny108), with OpenAI Codex assistance in modelling, derivation, writing and Lean checks. Proposed formalization of [Boundless Research CS-H-CI-0099](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0099.json). This is a new target following the [review of #593](https://github.com/BoundlessResearch/OpenProblems/pull/593).

## What is observed?

Consider a population of LLM trials on causal questions with independently established answers, such as deciding whether a candidate variable is a confounder. Fix the task family, model version and scoring protocol. Each trial has a latent state with three binary attributes.

* K records whether the model has retrieved the task-relevant domain premise. Diagnostic examples are separately graded factual checks about event order and a domain relation required by the question.
* R records whether the model can execute the required causal reasoning chain. Diagnostic examples are two independently scored applications of the same adjustment or counterfactual rule to isomorphic graphs with invented names and all factual premises supplied.
* P records whether the model's learned corpus preference points toward the correct answer before the item-specific evidence is used. Diagnostics could use two independent completions of evidence-masked cues with the answer options permuted and decoded back to a common label.

The seventh readout Y is correctness on the original question. Only the joint distribution of the six binary diagnostics and Y is available. The latent attributes, diagnostic error rates and eight conditional accuracies are unknown. This addresses the earlier review by making recovery from noisy measurements the central theorem. No experiment switches a model component on or off.

## Assumptions and interpretation

For one shared trial state, use independent diagnostic continuations and answer scoring. Each probe must measure only its designated attribute, with sensitivity exceeding the false-positive probability by at least g. All seven readouts are conditionally independent given the three attributes. Conditional independence and single-attribute measurement are substantive assumptions. Independent sampling seeds alone cannot ensure them. For example, a masked cue that still reveals a factual premise could confound P with K. The probe interpretation needs independent validation before empirical use. A corpus preference here is a behavioural tendency, not a recovered training record.

State probabilities are at least a>0. They need not factor across attributes. The conditional correctness table allows arbitrary interactions, including detrimental priors and tasks solved through alternative routes. Each contribution is the difference in conditional accuracy across one attribute at fixed values of the other two. There are four such contrasts per attribute. For example, the contribution of reasoning when knowledge is present and the prior is misleading is μ(1,1,0)−μ(1,0,0). These contrasts separate performance components within the measurement model. A causal interpretation as a change to internal circuitry would need additional structural assumptions. The theorem does not assert such an intervention.

Along any order of the three attributes, adding the corresponding successive contrasts to μ(0,0,0) gives μ(1,1,1). The full collection also reveals interactions by comparing the same contrast across backgrounds. No unique allocation of interactions to a single scalar per attribute is assumed.

## Observable discrepancy and proposed theorem

Each test omits a bit or replaces it by the bit minus a chosen number in [0,1]. Multiply the selected factors, optionally including Y. Conditional independence yields the moment formula in Statement.lean. Rational inputs avoid rounding. Choosing zero offsets gives every binary joint moment, so equality of these observables is equivalent to equality of the joint law by inclusion-exclusion. All test products lie in [−1,1]. The discrepancy d bounds the difference in their expectations. It is a population error bound, not a claim about finite-sample confidence.

The target asks for uniform stability of the correctness surface and all twelve contributions, even if the nuisance parameters themselves are not identifiable. The constants need not be optimal. At d=0 this implies identification. It also asks for an explicit failure when one designated second probe is missing, for each possible attribute.

## Argument for review

Fix a target state and two candidate models. For each attribute, center its first diagnostic at model one's emission probability for the opposite bit. Center its second diagnostic at model two's probability for the opposite bit. In model one, the first factor has zero conditional mean at the wrong bit. In model two the second factor does. The product therefore isolates exactly the same state in both moment expansions. These centers are comparison witnesses in a uniqueness proof. Estimation does not require knowing them beforehand.

For d ≤ ag/2, compare the uncentered second-probe means. Model one's desired emission is at least ag away from its own marginal mean in the desired direction, since the opposite state has mass at least a. Model two's opposite emission lies on the other side of its own marginal. Thus the cross-model factor has magnitude at least ag/2 with the same sign as the first factor. The three pairs contribute at least (ag²/2)³ in model one. Including state mass gives a denominator of at least a⁴g⁶/8. Using the moments with and without Y and the fact that conditional accuracy lies in [0,1] gives the bound 16d/(a⁴g⁶). Two such bounds give the contribution guarantee. For larger d the unit range already suffices.

For the missing-probe example take uniform independent attributes. In one model the answer reports the selected bit perfectly and the remaining diagnostic has error 1/4. In the other model the remaining diagnostic is perfect and the answer has error 1/4. Both give the same joint law of the observed pair, independent of the other probes. The conditional contrasts are 1 and 1/2. All other diagnostics have error 1/4 in both models.

## Sources

[Kıcıman et al.](https://arxiv.org/abs/2305.00050) motivate the causal performance question. [Gu's work on binary latent variables](https://arxiv.org/abs/2203.04403) studies identifiability in structured measurement models. The target here concerns stability of the task response surface without requiring identification of the entire measurement model. The specific diagnostics, assumptions and bounds are proposed here. Catalogue credit belongs to Boundless Research, CA-OP-LLM-1. See LICENSE and NOTICE.
