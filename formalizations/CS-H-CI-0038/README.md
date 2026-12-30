# CS-H-CI-0038 · Screening before causal discovery

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted with modeling, writing and Lean checks.

[Boundless Research TST-2](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0038.json) asks about minimax rates and FDR after screening. [Jia and Chen](https://arxiv.org/abs/2607.10755) motivate the question with Mendelian randomization. The catalogue specifies neither a loss nor an experiment sequence. This proposal targets discovery from causal tests in finite experiments. It does not assert a rate for numerical effect estimation or reproduce an estimator-specific result.

## Frontier

At any sample size X records the information available at decision time, including the association screen. For each law, the truth set consists of the labels with nonzero causal effects. The joint data law can include estimates and reuse of the screening sample. A decision kernel randomizes over subsets of screened labels. For each alternative, recall divides the number of true discoveries by the number of real effects. For each constrained law, the false discovery proportion divides false discoveries by the number reported, with zero for no reports. The global null makes FDR equal to the probability of any report. A separate alternative index allows a minimum signal strength restriction for power while retaining weak signals in FDR constraints.

For every such experiment, the target equates optimal worst-case recall to the minimum dual cost. The dual uses a probability distribution over alternatives, nonnegative prices for FDR constraints and a majorant at each observation for the weighted recall contribution less priced errors. Both extrema must be attained. Changing the experiment with sample size gives the exact risk sequence by subtracting recall from one.

## Inflation

Under the global null take the joint law of the k selected labels and the labels that would pass individual tests at level a/k. Marginal size controls each test before screening. No independence is required. A report occurs when the sets intersect. The target asks for the sharp worst-case FDR including saturation, endpoints and a matching distribution. This addresses multiplicity directly.

## MissRate
Let U be a fair binary baseline variable and let natural treatment be X=U. Under the null Y=U. Under the alternative Y equals one if U=1 or if X=1 and an independent Bernoulli responder R equals one. Write q=Pr(R=0)<1. Both models yield X=Y=U observationally. Setting X to one versus zero changes the alternative population mean by (1−q)/2, whereas the null effect is zero. This is an example without observational overlap.

Screen for an empirical association by requiring both treatment groups and a positive difference of sample means. In n+1 independent observations the screen fails only for the two constant sequences, with probability e=2^(−n). Thus b=1−e is the common pass probability. Conditional on passing, validate on m independent baseline-zero units under do(X=1). Any response certifies the alternative. The probability of no response under the alternative is r=q^m. Under the null it is one. The available decisions are to report the causal association or abstain, with reporting forbidden on screen failure.

There is no loss from reducing observations to failure, pass without response, and pass with a response. On pass without response the conditional observational data have the same law under both hypotheses whenever the event has positive probability in both. On a response one can always report. With one candidate, null FDR equals type I error and alternative FDR is zero. Reporting with conditional probability p on pass without response costs bp under the null and gains brp in power. The largest feasible bp is min(α,b), including b=0. Thus the optimal missed fraction is

    e + max(b−α,0) q^m.

With no validation and b≥α this equals 1−α. With m=n and q=1/2 it lies between 2^(−n) and twice that amount for 0≤α≤1. Even with the same fixed causal effect, observational law and screen, the information allowed at stage two changes the rate. A naive report on every passing screen has null FDR b.

