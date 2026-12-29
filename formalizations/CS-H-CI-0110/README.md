# CS-H-CI-0110 · Full support and perfect interventions

[Catalogue question](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0110.json)
based on [Buchholz et al., NeurIPS 2023](https://arxiv.org/abs/2306.02235),
Definition 1, Theorem 1 and the discussion following Lemma 9.

## Why these witnesses answer the question

The question asks for existence. In every nonempty finite coordinate set I
we take the latent and observed spaces both equal to I → ℝ. Both structural
matrices are zero, hence acyclic, so the structural equations reduce to
Z = ε. The target bijection is the identity in both models. Zeroing a
target row leaves it zero. The noise scale is 1 and the shift is positive.
Definition 1 permits a pure mean change on a root.

- joint constructs independent product noises. IsOpenPosMeasure gives
  positive probability to every nonempty open interval.
- visible uses the observation map on the product law. after uses that
  same map following the single-coordinate shift. The inequalities with
  identity readout explicitly require both latent laws to change.
- The first observation map is a homeomorphism with differentiable forward
  and inverse maps. The other is the identity. The alignment equation
  f' ∘ T = f therefore forces T = f. The final condition excludes even
  permutations with coordinatewise affine changes, including all permitted
  nonzero scalings. The targets can be revealed without repairing this failure.

## Construction

Apply h(x) = x + sin(x)/2 independently to standard Gaussian coordinates.
In the first model h is part of the mixing map. In the second its image
law is the noise law. The transformation commutes with translation by 2π.
This proves equality of all corresponding observed laws. The second
clause characterizes exactly which shifts commute in distribution with
an increasing scalar bijection under a full-support law.

This addresses joint identification of the representation. It leaves
identification of the graph alone open and does not contradict the
Gaussian theorem, since the transformed noise need not be Gaussian.

Bin Huang (@benny108), assisted by OpenAI Codex in derivation, Lean
formalization, verification, writing and submission.
