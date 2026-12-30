# TST-3 · Strict-subset tests under partial identification

Bin Huang (@benny108), assisted by OpenAI Codex in modeling, proof development, Lean verification and writing.

[CS-H-CI-0101](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0101.json) asks for a sample-size lower bound for deciding whether the true parameter belongs to a proper subset of its identified set. The title also mentions the width of the set. The two targets have different information requirements.

## Targets and errors

Let a world specify a latent real parameter and an observable law. Its sharp identified set is the image of the worlds with that law under the parameter map. The tested set must be specified from observables, so worlds with the same law use the same set. A positive decision asserts membership. The error bounds α and β are upper bounds on false positives and false negatives respectively.

The first part allows arbitrary types of worlds and observable laws. Even a rule told the entire law can meet both bounds exactly when either α + β ≥ 1 or membership is constant on every observational equivalence class. Here the oracle means an arbitrary assignment of probabilities to laws. No measurability or implementability of the assignment as a finite-sample test is assumed. Every data-based test induces such an assignment on its observable laws, which gives the lower bound.

## Adaptive experiment

At each round the auditor selects a query and gets one categorical answer. Both menus are finite and nonempty. A world may define an arbitrary distribution conditional on the full history and query. The history is stored newest first. Equality of path probabilities is required for every finite transcript. This ignores arbitrary choices of conditional kernels at unreachable histories. Singleton query menus include ordinary passive categorical sampling.

A rule draws a deterministic depth-n tree before the first query. This allows private randomization at any node by drawing all the coins in advance. An early decision can be carried to all descendants. For a binary label, the expected excess loss is the probability of an error minus its allowed bound in that world. Feasibility imposes both error guarantees uniformly.

* For every n and binary target, infeasibility is equivalent to a finite prior on worlds with strictly positive minimum average excess loss. The recursion minimizes the two terminal decision losses at depth zero. At each internal node it minimizes the sum over responses of continuation values with the prior weights multiplied by response probabilities. No division is needed at impossible histories. The latent world space need not be finite.
* For membership in a nonempty proper subset of even one sharp interval, any two worlds on opposite sides of the target with the same observable law force α + β ≥ 1. The converse uses a blind coin. At smaller error sums every finite budget is insufficient. Time zero is included. Empty targets, outer bounds containing unattainable values and a new measurement revealing latent information do not justify this argument.
* An observable width label can instead use the general finite-prior criterion. For a gap between two width hypotheses, restrict the world space to the retained hypotheses, keeping whole equivalence classes.

## Causal language-model evaluation

As an example, a prompt audit may report an ambiguity flag while leaving the causal mechanism behind the answer unresolved. Let w be the ambiguous fraction and t ∈ [0,w] the fraction of all cases in which a specified hidden mechanism is responsible among those flagged. If flag probabilities depend only on w, additional flag data cannot test a strict partition of [0,w]. The presence of ambiguity itself can be testable. This is a mathematical observation model and makes no empirical claim about a benchmark.

The distinction between latent parameters and identified sets follows [Manski](https://arxiv.org/abs/2204.11318) and [Romano and Shaikh](https://home.uchicago.edu/~amshaikh/webfiles/idset.pdf). See also [Bertanha and Moreira](https://arxiv.org/abs/1612.02024) on trivial power and [Nitinawarat, Atia and Veeravalli](https://arxiv.org/abs/1205.0858) on controlled observations. The proposed statement concerns exact feasibility at each sample size.
