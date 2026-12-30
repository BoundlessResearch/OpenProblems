# Bridge and treatment effect rates

[Causal A2](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0108.json)
asks when estimating an outcome bridge is harder than estimating the
average treatment effect (ATE). One motivation is inferring two proxies
from distinct pieces of text, as in [Chen et al.](https://arxiv.org/abs/2401.06687).
We study the statistical experiment after the proxies have been fixed.

## What the statement compares

A row contains binary treatment A, treatment proxy Z, outcome proxy W
and an outcome code with a real value. U indexes possible population
laws, with no finiteness condition on U. For each law the conditional
moment E[Y-h(A,W) | A,Z]=0 is written without division. It must have
a unique solution, uniformly bounded across laws. We assume the causal
conditions justifying the proximal g-formula when interpreting the
standardized contrast as an ATE. The moment alone is a statistical
restriction. The marginal law of W may vary across populations.

For n independent rows the bridge loss is the sum of squared errors in
all (A,W) cells with fixed positive weights. The ATE uses scalar squared
loss. Estimators are unrestricted functions of the entire sample. Model.rates
gives an exact risk threshold for each task and an equivalent test for
every proposed risk comparison. For a nonempty family and c nonnegative,
comparison means that the ATE minimax risk is at most c times the bridge
minimax risk. Taking c to zero along a sequence characterizes strict
rate separation when the bridge risks are positive.

The test uses posterior means, with zero at an impossible observation.
For a sample space of size N and target dimension D, it suffices to test
nonnegative prior weights on at most ND+1 laws. Normalization cancels.
A continuum of candidate laws may remain. This is a variational
characterization, without a claim of polynomial running time.

## Binary example

With signs for A, Z, W, let E[Z]=m and E[W | Z,A]=pZ for 0<p<1.
Two unknown signs s,t determine the outcome. Independently in each
record it is As/2 with probability 1-p and AZt with probability p.
The absolute outcome reveals which sign is observed. For n positive
the reduced report has only t with probability p^n, only s with
probability (1-p)^n, and both otherwise. The paper proves the reduction.
Reveal.binary checks the marginal, unique bridge and standardized
contrast. Reveal.paired gives minimax upper and lower bounds in that
report experiment, using unit weight for each of the four bridge cells.

The ATE to bridge squared risk ratio tends to zero exactly when p<1/2
and m=0. At the same proxy strength an imbalanced population can instead
give a positive limiting ratio. This is a statement about this family.
The general test does not assume binary proxies or a fixed marginal.

Related work includes [Kallus et al.](https://arxiv.org/abs/2103.14029),
[Bennett et al.](https://arxiv.org/abs/2208.08291) and
[Zhang et al.](https://arxiv.org/abs/2303.10134).

Bin Huang (@benny108). OpenAI Codex assisted with derivation,
formalization, verification and writing.
