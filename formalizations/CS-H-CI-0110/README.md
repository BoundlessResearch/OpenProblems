# CS-H-CI-0110 · Full support and perfect interventions

[Catalogue question](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0110.json)
based on [Buchholz et al., NeurIPS 2023](https://arxiv.org/abs/2306.02235),
Definition 1, Theorem 1 and the discussion following Lemma 9.

## Catalogue statement

OpenProblem asks only for existence of two admissible models. The latent
and observed dimensions may differ. Each model has a structural matrix
with a topological ranking, a product of full-support noise laws, a
bijection from environments to targets and a differentiable embedding.
The maps base and post are measurable solutions of the structural
equations for every input noise vector. Acyclicity makes those solutions
unique by induction on rank. Each targeted equation replaces the whole
row by a positive noise scale and a shift, leaving the other equations
unchanged. Each intervention must change the latent law.

sameLaws compares the induced observation measures in all environments.
aligned uses a permuted diagonal change T with nonzero scales indexed
by output coordinate. The final equation expresses N.A T = T M.A.
The negation excludes any T also matching the targets and the two
observation maps.

## Supporting construction

The separate proof instantiates the existence statement in dimension two.
Both graphs are empty and both target permutations are the identity.
Definition 1 permits a pure mean change on a root. The second mixing
map is the identity, so alignment would force the first map to be a
permuted scaling.

Apply h(x) = x + sin(x)/2 independently to standard Gaussian coordinates.
In the first model h is part of the mixing map. In the second its image
law is the noise law. The transformation commutes with translation by 2π.
This proves equality of all corresponding observed laws. A separate auxiliary
result characterizes exactly which shifts commute in distribution with
an increasing scalar bijection under a full-support law.

This addresses joint identification of the representation. It leaves
identification of the graph alone open and does not contradict the
Gaussian theorem, since the transformed noise need not be Gaussian.

Bin Huang (@benny108), assisted by OpenAI Codex in derivation, Lean
formalization, verification, writing and submission.
