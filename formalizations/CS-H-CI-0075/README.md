# How far can an interventional direct effect be from a natural direct effect?

Bin Huang ([@benny108](https://github.com/benny108)) · [ORCID](https://orcid.org/0009-0003-6759-8393)

A finite model for [Boundless Research CS-H-CI-0075](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0075.json). OpenAI Codex assisted with the derivation, Lean formalization and writing. [Miles et al.](https://arxiv.org/abs/1509.01652) study partial identification of the pure direct effect, including polytomous mediators. We use classical Fréchet bounds. The proof here targets a specific comparison under given marginal laws.

## Inputs and estimands

In baseline stratum x of mass w, write q for the probability that the control mediator equals m and yₐ for the probability that the binary potential outcome Y(a,m) equals one. All quantities except w depend on m. Assume these marginal probabilities are supplied. No cross-world independence is imposed. Arbitrary dependence is allowed among the mediator and the full potential outcome table within each stratum.

The natural contrast evaluates both arms at the individual's control mediator. The interventional contrast replaces that mediator by an independent draw from its conditional law given x. All sums below run over x and m.

    I = Σ w q (y₁ − y₀)
    L = Σ w [max(0,q+y₁−1) − min(q,y₀)]
    U = Σ w [min(q,y₁) − max(0,q+y₀−1)]

The greatest absolute discrepancy compatible with these inputs is max(I−L,U−I). Thus a tolerance ε holds uniformly exactly when both differences are at most ε. This assesses the largest possible gap, not the actual gap under an unknown joint law.

## Simultaneous attainment

For the upper endpoint take t₁=min(q,y₁) and t₀=max(0,q+y₀−1). Reverse the edge choices for the lower endpoint. Conditional on the realized control mediator j, generate each outcome bit independently with probability tₐ/q for j=m and (yₐ−tₐ)/(1−q) otherwise. A zero denominator occurs only on a null branch and can be assigned zero. Averaging restores yₐ, and the joint mass of the bit and mediator match is tₐ. One law therefore realizes all required edges at once for each endpoint.

Mediation.formula proves the exact maximum. Mediation.cost gives an equivalent two-sided linear certificate. These proof declarations are in the [supporting file](https://github.com/benny108/OpenProblems/blob/95196e67bb47a96b11f9b41c238da4acbd1782ba/research/CS-H-CI-0075/Mediation.lean), separate from this statement. These statements concern binary treatments and outcomes, finite strata and finite mediator spaces. They do not derive the marginal inputs from observational data.

## Relation to prior work

[Yu, Ge and Elwert](https://arxiv.org/abs/2407.02671) study differences between natural effects and their randomized interventional analogues. Here the question is uniform over every coupling consistent with the specified marginal inputs. For instance, in one stratum with two equally likely mediator levels and every conditional outcome probability equal to one half, the substitute is zero and the natural endpoints are −1 and 1. The product coupling has gap zero, so the worst-case interpretation matters.

The two-sided certificate uses the moment equalities in both signs. For each sign of the discrepancy, nonnegative weights on these rows must dominate the signed discrepancy at every atom and cost at most the tolerance. The normalization row fixes total probability. No observed sample or particular effect estimator is assumed.
