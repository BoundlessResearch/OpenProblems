# CS-H-CI-0102 · When can a held-out audit detect a missing text feature?

Bin Huang (@benny108). OpenAI Codex assisted with design, analysis, writing and Lean verification.

[Catalogue TST-4](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0102.json) asks whether representation sufficiency is testable and what restrictions on residual effects make testing possible. This proposal studies a randomized audit motivated by [text outcomes](https://arxiv.org/abs/2503.00725), [latent textual treatments](https://arxiv.org/abs/2602.15730) and [exposure-mapping specification tests](https://arxiv.org/abs/2605.09726). The observation model, exact risk identity and proposed separation bounds below are specific to this panel design.

## Experiment and null

Train or select the representation on a separate split. Freeze it, the audit texts, their orientation, blocks and gap thresholds before collecting any audit labels. Condition on this design. Each of n distinct representation values has two distinct texts. For example, versions may differ in a predeclared semantic edit that the representation discards. Blocks group edit families across representation values. A block can contain one pair.

For each pair independently, a fair coin X selects one text. Observe the selection and a binary human label Y, with success probability p(text). Labels are conditionally independent across pairs. The function p is unknown and may have a different baseline in every pair. Both texts are known but only one is labelled. Sufficiency means that the conditional law of the binary label factors through the representation on the entire held-out panel. This is not a claim about unobserved texts or the validity of the human labels themselves.

## Testing guarantees requested

A randomized test can use every selection and label and the frozen panel, without access to p. Its risk is worst null rejection plus worst alternative acceptance. The two worst cases may use different worlds. The proposed target asks for all of the following.

* With unrestricted failure of factorization, minimax risk equals one. Even large violations are undetectable when directions vary freely by pair.
* Under an exact residual magnitude δᵢ in each pair and an unknown common direction per block, determine the exact minimax risk. The overlap expression uses a uniform mixture over block signs as a candidate least-favorable distribution. The test must work for **every** sign assignment and every admissible baseline. No prior is assumed in the definition of risk.
* When the residual magnitude is at least δᵢ with a common direction per block, establish two finite-sample guarantees. Write I for the sum of δᵢ²δⱼ² over unordered distinct pairs in the same block. At I ≤ 1/16 every test has risk at least 3/4. At I ≥ 4096 the specified weighted quadratic test must have risk at most 1/4. The numerical thresholds are conservative proof targets.

For equal gaps δ and block sizes b₁,…,bᵣ, the information is δ⁴ times the sum of bⱼ(bⱼ−1)/2. A single shared direction gives separation of order n^(−1/2). Bounded block sizes with linearly many within-block pairs give n^(−1/4). Singleton blocks contribute nothing, even for deterministic opposite labels. Unequal gaps and unbalanced blocks are included in the Lean target.

## Why the rate is plausible

Encode X=Y as +1 and X≠Y as −1. Randomization gives this sign mean p(text₁)−p(text₀), cancelling the baseline. Under the null the signs are independent fair coins. A centered family with complementary label probabilities gives a candidate hard subexperiment in which the assignment adds no information about the signs. A proof of the exact risk must also show that a test attaining the overlap has constant error over the block-sign orbit.

For the separation lower bound, a possible route is to expand the second moment of the mixture likelihood ratio. Within a block only even subsets survive sign averaging. Pairing their indices suggests an exponential bound in I. For the upper bound, write aᵢ for δᵢ times the absolute true gap. The quadratic statistic has alternative mean μ equal to the within-block sum of aᵢaⱼ, at least I. The sum of aᵢ in any block is at most 1+√(2μ), since each aᵢ is at most one. Controlling covariance from pairs sharing an index is essential with unequal signals.

Local supporting lemmas verify factorization, separation from the null, the single-pair sign law and realizability of centered alternatives. The minimax and separation claims remain proof obligations.
