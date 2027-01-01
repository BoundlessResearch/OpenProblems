# A11 · Uniform recovery of non-Gaussian DAG orientations

Bin Huang ([@benny108](https://github.com/benny108), [ORCID](https://orcid.org/0009-0003-6759-8393)). OpenAI Codex assisted with derivation, formalization and writing.

[Boundless Research CS-H-CI-0005](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0005.json) asks for upper and lower sample complexity bounds without latent variables. This proposes the uniform interpretation with no minimum separation. All vertices are observed. D may enumerate every acyclic orientation of the known skeleton. The coefficient matrices can be fixed in advance for every hypothesis. The challenge is to recover the entire orientation.

## Quantifiers and interpretation

The topological rank rules out cycles. B(i,j) is nonzero exactly for an arrow i to j. The response map must solve the structural equations for every noise vector. Fresh observations and independent vertex disturbances are encoded by the product mass. Nondegenerate finite support implies non-Gaussianity. The alphabet may be shared since probabilities and values vary by node. No centering restriction is imposed. A rule gives a probability vector on D for every data set.

For each finite n, the maximin success probability is exactly 1/|D|. The upper guarantee on success uses only a binary subclass, so also bounds any larger model class containing it. Uniform guessing works regardless of the observation law. A target success above this baseline therefore requires infinitely many samples in the uniform sense. For each fixed positive disturbance probability the construction need not be difficult as n grows.

## Construction

With N = n|V| take independent Bernoulli disturbances of parameter q = min(1/2, ε/(N+1)). With probability at least 1−ε all disturbances vanish. Induction along the rank makes every output zero. Some orientation receives probability at most 1/|D| on that history. Even perfect recovery elsewhere adds at most ε. This proves an infimum statement without using degenerate noises.

The companion two-node example has coefficient one. With independent Bernoulli(p) root and child disturbances the observations are (U,U+W) or their reversal. A strict inequality reveals the direction. When all W vanish both histories coincide. Fair tie breaking gives exact worst-case error (1−p)^n/2.

## Scope and sources

[Shimizu et al. (2006)](https://www.jmlr.org/papers/v7/shimizu06a.html) study population identification. [Jin (2026)](https://arxiv.org/abs/2608.15840) analyzes quantitative bivariate direction recovery. Here disturbance variance may approach zero and the distributions have atoms. The statement leaves rates under extra regularity, continuous-noise restrictions or fixed likelihood margins open. It makes no priority claim.
