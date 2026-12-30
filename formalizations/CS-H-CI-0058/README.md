# CS-H-CI-0058 — doubly robust betting on finite record spaces

Bin Huang (@benny108), assisted by OpenAI Codex.

[B3](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0058.json)
asks for a finite-sample doubly robust e-process. This construction allows
arbitrary finite record and cell types. The history lists newest records
first. P gives the next-record law for every history, including histories
of zero probability. Each bet is fixed before the next observation.

## Interpretation

For a policy value, z is the context-action pair and direct computes
the predicted reward averaged over actions under the target policy.
The representing weight is then the target probability divided by the
logging probability under overlap. The regression and weight in the
calibration identities are population quantities. Neither enters capital.

At each history an exact regression or exact weight permits zero budget.
With two approximate fits the supplied budget must bound absolute product
bias. M bounds the magnitude of the centered, budget-adjusted score.
The hypothesis constrains each conditional target separately.

Capital starts at one and remains positive. The statement includes the
conditional supermartingale inequality, the expected payoff at every
history-based bounded stop and a crossing bound for every finite horizon.
Under uniform separation it also bounds the probability of missing the
threshold. This excludes the trivial constant process as a general answer.

## Sources

The score follows [Chernozhukov, Newey and Singh](https://arxiv.org/abs/1802.08667)
and reuses the finite bias calculation from my CS-H-CI-0045 work.
[Waudby-Smith et al.](https://arxiv.org/abs/2210.10768) already develop
anytime-valid doubly robust off-policy inference. This bounded construction
does not claim priority or cover unbounded scores.
