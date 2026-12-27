# A28 · Learning a latent treatment dictionary from two samples

Bin Huang (@benny108). OpenAI Codex assisted with modelling, derivation, writing and Lean checks. This is a proposed formalization of [Boundless Research CS-H-CI-0086](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0086.json). The rate argument below awaits review. Statement.lean defines the conjecture only.

## Experiment and target

A28 asks how learning a treatment feature from text affects the minimax rate. The entry leaves the sampling design and representation class open. Its proposed bound in §16.6 motivates separating errors in the manipulated feature and the background. We specify a paired intervention map and study learning a finite dictionary without assuming that neighbouring strings have similar meanings.

Each context presents two strings in arbitrary display order. One is intended to express the feature and the other its absence. A single unknown function of the string assigns these binary labels, so repeated strings share a label. Another pair of latent maps gives the actual rendered feature and background coordinates. For each display slot, their mean absolute errors relative to the intended label and common context are bounded by G and H respectively. The response in each context lies in [0,1] and is 1-Lipschitz in the sum metric. The target averages the contrast between feature values 1 and 0 at the same intended background. This intervention map is an assumption. The claim does not identify effects without one.

The public list contains all strings. Each context independently enters a supervised training sample with probability p and an outcome sample with probability q, independently of training. Training reveals both intended labels. Outcome sampling reveals both responses to the rendered texts in display order. It does not identify the intended treatment arm. A learner may exploit repeated strings and any partial observations. Distinct strings are allowed, so no transfer across unrelated contexts is guaranteed. The sole randomness is panel inclusion. Outcomes are fixed potential responses. This differs from adaptive validation of noisy outcome annotations in C11.

All numerical quantities are rational. The loss is squared error, averaged over both masks. The constants must work simultaneously for all positive population sizes and all four parameters in [0,1]. Estimators can depend on these parameters but only see Data. Randomizing a prediction with finite rational probabilities cannot improve squared risk over its conditional mean.

## Proposed rate and argument

Write s=pq. The proposed mean squared error has order

    (G+H)² + (1−s)/(1+ns).

Thus render errors contribute an additive term on the root-risk scale up to constants. The two sampling probabilities multiply because an outcome with unknown orientation need not reveal even the sign of the contrast. If either panel is absent, uncertainty can remain constant. With both panels complete only the rendering term remains.

**Upper bound.** If ns < 1/2, predict zero. Risk is at most one and the sampling term is at least 1/3. Otherwise form the signed rendered difference on each overlap, sum and divide by ns. This estimates the mean signed rendered difference without bias. Its variance is at most (1−s)/(ns) by independence and boundedness. This is at most three times the sampling term. The absolute difference from the controlled estimand is at most 2(G+H) by the Lipschitz inequality and the two per-slot budgets. Squaring gives an upper constant of four.

**Rendering lower bounds.** Fix distinct strings, label the second slot one, and take the intended context to be zero. Compare the zero response to the following alternatives, keeping both panels observationally identical.

* Render feature coordinates 0 and 1−G with exact backgrounds. The alternative response max(0,x−(1−G)) vanishes at both observed coordinates and gives controlled contrast G.
* Render exact feature coordinates and backgrounds 0 and H. The alternative response min(x,max(0,H−y)) vanishes at both observed coordinates and gives controlled contrast H.

Both alternatives have the required range and Lipschitz constant on the unit square. The larger contrast forces worst-case squared risk at least max(G,H)²/4, hence at least (G+H)²/16.

**Sampling lower bound.** Use distinct strings, exact rendering and fixed zero background. Partition the contexts into blocks. Give each block an independent uniform sign. Independently choose a fair orientation for each pair. For a positive sign set the response to x and for a negative sign set it to 1−x. The target is the size-weighted mean of block signs. In any block without an overlap, training reveals only independent orientations and outcome-only pairs show independent random permutations of (0,1). Their joint law is independent of the block sign. Equivalently, flipping that sign and reversing all outcome-only orientations in the block preserves the data and the uniform prior. Conditional variance therefore gives a risk lower bound of

    sum over blocks of (block size / n)² (1−s)^(block size).

For s > 1/2 use singletons, giving (1−s)/n. For s ≤ 1/2 take block size d = min(n, floor(1/(2s))) with d=n at zero. Keep all full blocks and put any remainder in a final block. Full blocks cover at least n/2 contexts. Each has no overlap with probability at least 1−ds ≥ 1/2. Their contribution is at least d/(4n). Since d ≥ n/(4(1+ns)), this is at least 1/16 of the sampling term. A finite prior average lower bounds worst-case risk. Taking the maximum of the sampling and rendering bounds yields a common lower constant 1/32.

## Scope and sources

The dictionary and sampling experiment are modelling choices. The following works motivate distinct aspects of the question. The rate above is proposed for this experiment only.

* [Causal Inference with Generative Artificial Intelligence](https://arxiv.org/abs/2410.00903) studies text treatments and internal representations.
* [Causal Effect Estimation with Latent Textual Treatments](https://arxiv.org/abs/2602.15730) motivates separating the manipulated feature from background variation.
* [Causal Inference on Outcomes Learned from Text](https://arxiv.org/abs/2503.00725) addresses learned outcomes, a separate observation problem.

Catalogue credit belongs to Boundless Research, CA-OP-A28. See the repository LICENSE and NOTICE.
