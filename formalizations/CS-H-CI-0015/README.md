# CS-H-CI-0015 · Sample limits for sparse causal representations

[Catalogue A5](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0015.json)
asks for a sample-complexity lower bound for causal representation learning.
Here the recovery target is the mixing matrix. The experiment measures
independent draws, including repeated draws in the same environment.

## Model and observation access

The latent structural matrix is zero. Each of d blocks contains two
independent root variables. In each draw a root is zero with probability
1-p and otherwise is a fair sign. Activation probabilities may vary across
coordinates and draws in a fixed design. A probability of zero fixes a
root to zero. The block partition can be known to the estimator.

Each block uses the identity or a rotation with cosine 3/5 and sine 4/5.
The supporting lemma matrixData relates the observed blocks to matrix
multiplication. The estimator receives only the mixed data. The target
has unit columns and the loss allows arbitrary column permutations and
signs. A successful estimate has maximum entry error at most 1/12.

## Sample threshold

A successful real matrix output determines every rotation bit by thresholding
first-row maxima at 9/10. Thus any output distribution reduces to a finite
distribution on bit vectors without lowering success. The Lean statement
allows arbitrary finite randomization with data-dependent real matrices
and weights.

If q is a block's probability of never activating, its success factor is
1-q/2. The product of these factors is the exact worst-case optimum. When
every coordinate has activation probability p, n draws must satisfy

    (1 - (1-p)^(2n)/2)^d ≥ 1-δ

to achieve failure probability at most δ. For 0 < p ≤ 1/2 and 0 < δ ≤ 1/4
the sample size has order log(d/δ)/p. If a block is always zero, one can
only guess its bit. With no draws the threshold is 2 to the power minus d.

The lower bound transfers to any containing class with the same observation
access and loss. The matching estimator uses this particular family. The
result does not assume the full set of design and regularity conditions in
Lee et al. and makes no claim of sharpness for general causal graphs.

## Sources

- Lee, Jin and Aragam, [Beyond identifiability](https://arxiv.org/abs/2603.25796).
- Spielman, Wang and Wright, [Exact Recovery of Sparsely-Used Dictionaries](https://arxiv.org/abs/1206.5882), for the coverage obstruction.

Bin Huang (@benny108), assisted by OpenAI Codex in derivation, Lean
formalization, verification, writing and submission.
