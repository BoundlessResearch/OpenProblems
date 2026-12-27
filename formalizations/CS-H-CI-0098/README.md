# CS-H-CI-0098 · Matched contrasts for causal judgments

Bin Huang (@benny108). OpenAI Codex assisted with design, writing and Lean code.

[Catalog question](https://boundlessresearch.github.io/OpenProblems/brief/CS-H-CI-0098.txt). [Huntington-Klein and Murray](https://arxiv.org/abs/2412.10635), [Lee et al.](https://arxiv.org/abs/2508.07221) and [Yang et al.](https://arxiv.org/abs/2507.02928) motivate a common evaluation. Their tasks and reported metrics differ. The design targets prospective comparisons on matched cases.

## Protocol

Fix the model, decoding policy, item weights and candidate confounders. Freeze expert adjudication and a proxy key independently before collecting answers. Use equal-size batches, one decision per candidate and a common integer score such as the count of correct classifications. Cross six binary factors in this order.

1. Rescore each saved answer batch against the proxy and expert keys. Keep both keys hidden during generation.
2. Compare autonomous answers with final human decisions assisted by the model. Randomly assign reviewers within expertise blocks and avoid repeat exposure to a case.
3. Randomize two pretested meaning-preserving wordings in fresh sessions.
4. Withhold or supply a verified domain fact using a length-matched control.
5. Use a matched neutral instruction or a structured causal-path checklist.
6. Use randomly assigned opaque aliases or familiar names with a premeasured prior association, preserving explicit relations and the grading key.

The last three interventions probe knowledge access, reasoning support and prior cues. Attributing these contrasts to internal mechanisms requires independent evidence of isolation. The first factor measures grading sensitivity. To study expert advice at inference time one would need another input factor.

## Decision rule

The 32 generation conditions each yield two scores. False denotes the first level. A coefficient selects a subset of factors to difference while holding others at baseline. The empty subset gives the baseline. The other 63 coefficients sum to the endpoint gap. For any fixed setting of the last three probes, compare the eight grading, role and wording conditions using the same contrasts.

Predeclare practical margins. For each factor compute its paired high-minus-low differences at every fixed setting of the other factors. Report sensitivity if any absolute difference exceeds its margin. Report sign reversals and joint terms separately. Multiple factors can matter, and opposing effects can cancel. This finite-panel decision needs no assumption of additivity. Population inference would additionally require uncertainty analysis accounting for case and reviewer clustering.

The target gives inversion, equality of all effects exactly up to a common score shift, and minimal coverage for recovering every effect from direct cell scores. Necessity concerns unrestricted integer score pairs. Known constraints between keys or a smaller target can reduce coverage. No empirical outcome is asserted.
