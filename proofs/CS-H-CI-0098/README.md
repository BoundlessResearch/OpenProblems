# CS-H-CI-0098 — Separating scoring, assistance and wording

AI-assisted / unverified partial progress. Bin Huang (@benny108), with OpenAI Codex.

[Huntington-Klein and Murray](https://arxiv.org/abs/2412.10635), [Lee et al.](https://arxiv.org/abs/2508.07221) and [Yang et al.](https://arxiv.org/abs/2507.02928) study different tasks. Restrict comparison to a shared binary candidate-confounder decision. Downstream estimation improvements alone do not measure identification accuracy.

Freeze cases, candidates, information budget and model version. Randomize two meaning-preserving prompts within cases in independent sessions. For each recommendation record the automated answer and the final decision of a human shown that recommendation. Randomize reviewer assignments, preventing repeat exposure to a case. Include an independent human-only arm to estimate the benefit of assistance over unaided judgment. Rescore each frozen output against both precommitted proxy labels and independently adjudicated blinded expert labels. Do not expose labels to respondents. Supplying expertise as input would require another factor.

Let a through h denote mean accuracies in binary order (scoring, role, wording), with 000 denoting proxy, automated, original. The saturated baseline-coded contrast is

    h-a = (e-a)+(c-a)+(b-a)
        + (g-e-c+a)+(f-e-b+a)+(d-c-b+a)
        + (h-g-f-d+e+c+b-a).

Expansion proves the identity. Subtracting lower-order terms from each successive cell uniquely recovers the three simple effects, three pair interactions and triple interaction. Endpoints alone cannot distinguish a+(h-a)×scoring from a+(h-a)×wording. Interactions prevent a unique allocation to main factors without a convention.

For n binary decisions without abstentions, let d be the number of label disagreements and x the number agreeing with experts among those d. On all other cases the scores cancel. The expert-minus-proxy accuracy gap is (2x-d)/n, bounded in absolute value by d/n. This is sharp by always selecting either label on disputed cases. Thus 4% disagreement rules out a scoring-only explanation of a 10-point gap on the same outputs. See diagonal and scoring in the companion [integer checks](../CS-H-CI-0099/README.md).

Prespecify a practical margin and simultaneous intervals accounting for case and reviewer clustering. Report paired answer flips even if net prompt effects vanish. Declare equivalence only for intervals wholly inside the margin, material effects only for intervals wholly beyond it, otherwise leave unresolved. Report interactions by stratum. Actual attribution across publications still requires matched replications and assessment of population, task and version differences. No such experiment is claimed here.
