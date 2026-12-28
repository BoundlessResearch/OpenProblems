# CS-H-CI-0098 · When can expert grading change a causal capability comparison?

Bin Huang (@benny108), with OpenAI Codex assistance in design, writing and Lean. [Catalogue entry](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0098.json).

[Lee et al.](https://arxiv.org/abs/2508.07221) study automated discovery, [Yang et al.](https://arxiv.org/abs/2507.02928) study imputation, and [Huntington-Klein and Murray](https://arxiv.org/abs/2412.10635) evaluate causal knowledge against expert judgments. These tasks differ. The catalogue asks for a prospective experiment disentangling the comparisons. The following exact design question is proposed here, not attributed to those papers.

## Matched protocol

Use short texts about a treatment, outcome and one candidate on the only possible backdoor path. The benchmark has no additional common causes or selection effects. The adjustment key is inclusion for the fork T ← C → Y and exclusion for chains or a collider. This is a restricted text-based adjustment task. The arrow from the candidate toward treatment is independently verified. The candidate-to-outcome direction has a proxy reading and a hidden expert reading. A false first arrow fixes both keys at exclusion. Only true first arrows are eligible for a disagreement. Each eligible item can have either hidden direction independently, subject to the stated count constraint.

For each candidate, cross two meaning-preserving wordings and familiar versus masked names. Record the model's two inferred arrows for each rendering. Supplying a verified fact replaces the first reading only. A checklist computes the fork decision from the resulting pair. Without it the decision uses a saved unaided response indexed by rendering and first-arrow value. Assistance exposes this same automated advice to a reviewer. An override replaces it with the reviewer's independent path assessment. The override policy and assessment are fixed by rendering across fact and checklist arms. This restriction is part of the protocol and can be checked in the saved panel.

Randomize session order and reviewer assignment within expertise blocks. Use fresh sessions and keep expert outcome labels out of prompts. The model conditions on the resulting matched panel. It measures operational effects, without identifying internal cognitive mechanisms or deciding which historical paper is correct.

## Separating the comparisons

With a verified positive first arrow, a wording change under automated, fact-supplied checklist scoring changes the answer exactly when the inferred outcome arrow changes. With wording and names fixed, supplying the first arrow changes the automated checklist answer exactly when the model missed that arrow but inferred the outcome arrow. Assistance changes the fact-supplied checklist answer exactly when a reviewer overrides and independently reaches the opposite adjustment decision. These equivalences are required in OpenProblem.

## Identification question

Let A(c) be the known proxy correct count in setting c. If candidate x has a wrong proxy label, the binary expert label must be its complement. Its correction vector shift(x) is +1 wherever the decision disagrees with the proxy and −1 elsewhere. The total correction D is the sum over wrong labels. Expert scores are A+D. For any factor at fixed remaining settings, the expert contrast equals A(on)−A(off)+D(on)−D(off). Thus recovering every grading effect D(c) determines the role and prompt contrasts under both keys, the factual, checklist and naming effects and all interactions by repeated differences. Conversely these grading effects are themselves among the requested comparisons.

P describes the possible numbers of wrong proxy labels, for example from an external audit. The cost of obtaining this information is separate. Without such information allow every count. All placements at allowed counts must be covered. One query reveals one shared expert label. Previous corrections translate every remaining sum equally. The two branches keep the remaining count or reduce it by one. An impossible history needs no queries. The list split in audit permits a different next candidate for every answer history.

For n eligible candidates let m be the largest multiplicity of a correction vector. With a single known interior count the proposed budget is n−m. With several counts of minimum spacing d it is max(n−m, n−d+1). The statement uses pairwise inequalities to avoid undefined minima. It requires an allowed count strictly between zero and n. Endpoint-only sets are excluded because the entire panel then either flips or stays unchanged. No disjointness of attainable sums is assumed. For example, two opposite vectors sum to zero even though two labels changed. Establishing the lower bound requires handling such cancellations and adaptive query choices.

## Comparison-only audit

Subtract the all-off reference correction from every coordinate. This keeps all pairwise setting differences, including role, prompt and interaction contrasts, but discards a common shift. With unrestricted expert disagreements the exact query count is the number of eligible candidates whose decisions vary across settings. A constant decision changes every score equally when the key flips. Any unqueried varying item permits two expert completions differing at just that item and reversing its contribution to a comparison. Thus a panel of constant decisions needs no comparison-only queries even when its absolute expert scores require auditing every eligible item. This distinction and the path-specific equivalences are additional targets beyond the original adaptive budget.
