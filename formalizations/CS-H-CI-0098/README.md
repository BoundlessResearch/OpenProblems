# CS-H-CI-0098 · When can expert grading change a causal capability comparison?

Bin Huang (@benny108), with OpenAI Codex assistance in design, writing and Lean. [Catalogue entry](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0098.json).

[Lee et al.](https://arxiv.org/abs/2508.07221) study automated discovery, [Yang et al.](https://arxiv.org/abs/2507.02928) study imputation, and [Huntington-Klein and Murray](https://arxiv.org/abs/2412.10635) evaluate causal knowledge against expert judgments. These tasks differ. The catalogue asks for a prospective experiment disentangling the comparisons. The following exact design question is proposed here, not attributed to those papers.

## Matched protocol

Freeze candidate confounders, the causal question and both grading rules before running the panel. A candidate is a binary inclusion decision. Use an independently adjudicated expert label and a cheaper proxy. Neither label appears in the prompt. Each item has one key pair shared by all sessions. Cross these five binary settings within candidate.

* Automation records the model answer. Assistance records a reviewer's final decision after seeing that answer. Randomize reviewers within expertise blocks and prevent repeat exposure to a candidate.
* Randomize two pretested meaning-preserving wordings.
* For factual knowledge, supply a verified background fact or a length-matched control, withholding the label.
* For reasoning support, offer a causal-path checklist or neutral instructions.
* To probe prior associations, use familiar names or opaque aliases, retaining the same explicit causal relations and key.

Use fresh sessions, counterbalance order and fix decoding policy. Keep the 32 decisions and rescore against each key. The analysis conditions on this realized matched panel. It assumes no independence of answers. The manipulations measure operational sensitivities. Claims about internal mechanisms would additionally require evidence that each intervention isolates the intended mechanism.

## Identification question

Let A(c) be the known proxy correct count in setting c. If candidate x has a wrong proxy label, the binary expert label must be its complement. Its correction vector shift(x) is +1 wherever the decision disagrees with the proxy and −1 elsewhere. The total correction D is the sum over wrong labels. Expert scores are A+D. For any factor at fixed remaining settings, the expert contrast equals A(on)−A(off)+D(on)−D(off). Thus recovering every grading effect D(c) determines the role and prompt contrasts under both keys, the factual, checklist and naming effects and all interactions by repeated differences. Conversely these grading effects are themselves among the requested comparisons.

P describes the possible numbers of wrong proxy labels, for example from an external audit. The cost of obtaining this information is separate. Without such information allow every count. All placements at allowed counts must be covered. One query reveals one shared expert label. Previous corrections translate every remaining sum equally. The two branches keep the remaining count or reduce it by one. An impossible history needs no queries. The list split in audit permits a different next candidate for every answer history.

For n candidates let m be the largest multiplicity of a correction vector. With a single known interior count the proposed budget is n−m. With several counts of minimum spacing d it is max(n−m, n−d+1). The statement uses pairwise inequalities to avoid undefined minima. It requires an allowed count strictly between zero and n. Endpoint-only sets are excluded because the entire panel then either flips or stays unchanged. No disjointness of attainable sums is assumed. For example, two opposite vectors sum to zero even though two labels changed. Establishing the lower bound requires handling such cancellations and adaptive query choices.

This replaces the free score tables of #253 with binary shared-key constraints and a minimax identification question. Unlike #1445, no independent diagnostic probes or latent-state model are assumed. The target concerns exact recovery on the matched panel. Generalization to new candidates and the actual source of differences in historical studies remain empirical questions.
