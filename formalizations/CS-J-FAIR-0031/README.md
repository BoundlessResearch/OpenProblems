# Generalization under path-specific fairness

[Fair OP-C5](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0031.json)
asks for minimax rates under path-specific or counterfactual fairness.
This statement chooses the path-specific branch. It treats the paired
data experiment in which the intervention is available, for example
through controlled text generation with fixed background content.

## Sampling and target

Each independent observation has a type s drawn from an unknown law
p on a finite alphabet S. The known maps base, path and label give
the reference input, its counterpart with the protected attribute
changed along designated paths only, and the binary reference label.
Background variables are held fixed in a pair. No estimation of
unobserved counterfactuals from unpaired records is included.

A classifier b gives a prediction probability in [0,1]. Pair.gain is
conditional expected accuracy on the reference input. Pair.effect
subtracts the reference score from the intervened score. Fair rules
have zero population mean effect. This allows effects on different
individuals to cancel. The class K is compact under pointwise
convergence and contains the zero classifier for feasibility.

## What is minimized

Pair.cost is the maximum of population accuracy regret to an exactly
fair comparator and absolute population effect. The learner selects
a classifier from K given n rows. We average cost over training data.
A single learner must work for every law and every fair comparator.
This includes an optimal fair comparator, which exists by compactness.
The learner may use a tolerance on the empirical effect.

For n positive, scale specifies the unique r in (0,1] solving
r exp(n r²) = 1. The upper bound is 8 |S| r. For flipPair the
lower bound is r/8 even with all scores on two inputs. A structural
realization has a background bit s, reference protected attribute
A = 0, mediator A XOR s, classifier input equal to the mediator,
and label s. Switching A on the edge to the mediator produces the
paired input 1-s. The balanced population admits the identity rule.
An imbalanced population requires equal scores for exact fairness.

Thus for a fixed alphabet budget m ≥ 2 the worst experiment with at
most m row types has minimax order sqrt(log n / n). Indeed w = n r²
satisfies 2w + log w = log n, giving log n / 3 ≤ w ≤ log n / 2 for
n ≥ exp(2). The Lean statement uses the exact finite-sample scale.
The dependence on growing m is not asserted to be sharp.

See [Nabi and Shpitser](https://arxiv.org/abs/1705.10378) and
[Plecko and Bareinboim](https://arxiv.org/abs/2207.11385) for causal
fairness definitions and identification context.

Bin Huang (@benny108). OpenAI Codex assisted with derivation,
formalization, verification and writing.
