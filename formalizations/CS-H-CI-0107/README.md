# CS-H-CI-0107 · How many prompt calls identify a causal root?

Bin Huang (@benny108). OpenAI Codex assisted with formulation, analysis, writing and Lean verification.

[Catalogue LLM-3](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0107.json) asks for a complexity account of language-model causal discovery. We propose a minimax problem with limited feedback. The sample and decision-tree complexity conjectures below are specific to this protocol.

## Causal model and query semantics

The known undirected skeleton has n edges. The causal DAG is obtained by orienting all edges away from one unknown root. There are n+1 distinguishable graphs. The path and star have the same hypothesis count but very different edge partitions. A path query tests a threshold on the root index. A star query tests whether a particular leaf is the root. Reporting the root recovers every edge.

One call asks which endpoint is the direct cause, using one of the two presentation orders. Recode both wordings to the same binary edge direction. The planner knows a lower bound γ on the conditional accuracy averaged over a fresh fair choice of order. It receives no likelihood table, prior or oracle for calibration. Conditional on any previous calls and replies, the two probabilities can vary arbitrarily subject to that bound. The channel sees the current wording and past transcript, but cannot see private future choices or the rest of a committed batch. Reusing a deterministic order can be completely uninformative. The assumption is a model of directional competence and must be justified separately in any empirical application.

Strategies are rational mixtures of contingent plans. The seed can pre-sample fresh independent order coins for every possible decision node. A batch fixes every edge and wording before seeing replies. The channel may react within a batch. A history is stored newest first. The call cap applies on every branch, and success must be at least 3/4 for every root and admissible channel. Fixed order disables the reversed wording. The paired regime permits either order without requiring two calls per edge.

## Conjectured minimum worst-case calls

Each entry gives the scale after multiplying calls by γ². All six comparisons require universal positive constants, simultaneously for n ≥ 4 and 0 < γ ≤ 1/4.

| Skeleton | One batch | Two batches | Sequential |
| --- | --- | --- | --- |
| Path | n | floor(√n) | log n |
| Star | n log n | n(1+log log n) | n |

These are information-theoretic bounds over all legal randomized decision trees. They quantify the effect of parallel feedback on sample complexity. They do not count the runtime of a particular planner or claim a Turing-machine runtime bound. A useful test for the two-batch star conjecture is whether a first round can screen the null leaves sufficiently to pay for high-confidence confirmation of the survivors under adaptive noise. The path instead permits ordered localization. [Agarwal et al., COLT 2017](https://proceedings.mlr.press/v65/agarwal17c.html) study limited adaptivity in related coin and bandit experiments. The paired history-dependent channel and the joint target here are proposed for this catalogue question.

## Intervention benchmark and scope

A perfect intervention reveals all incident edge orientations. The formal comparison fixes the intervention set before observing outcomes. Adjacent roots differ on their connecting edge alone. Thus one hub intervention suffices on the star and the path needs floor((n+1)/2) interventions. An intervention can provide multiple bits. The catalogue's general DAG comparison has different information and graph assumptions, so its asymptotic order is not imposed on this restricted family.

The single-order impossibility and the intervention benchmarks have local supporting proofs. The six noisy minimax rates remain conjectural. This submission requests statement review.
