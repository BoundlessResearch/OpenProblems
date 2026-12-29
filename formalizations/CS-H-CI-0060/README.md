# Width of honest intervals for subgroup treatment effects

[Causal B7](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0060.json)
asks how averaging changes the optimal interval width. A region may
contain adjacent sites or a dispersed set of covariate values. For
example, a subgroup can be specified by a fixed text classification
rule applied before treatment. No subgroup is chosen after sampling.

## From a trial to the Lean statement

Draw X from known mass μ on S. Independently assign A uniformly in
{-1,1}. For a signed binary outcome Y record X and the sign of AY.
If the difference between the two conditional outcome means is f(x),
the conditional mean of AY is f(x)/2. Thus row is the exact mass
function on S × Bool. Every allowed f occurs by taking the arm means
to be ±f(x)/2. The samples in iid are independent.

For a positive-mass set G take ν(x) = μ(x) 1{x in G} / μ(G).
Then mean ν f is its conditional average treatment effect. Signed
weights also allow contrasts. F may impose smoothness across sites.
It is compact, convex, symmetric about zero and bounded by one.

## Width criterion

honest requires ordered endpoints and miscoverage at most α at each
f in F. Let Ω be the largest absolute target over f in F satisfying
n Eμ[f²] ≤ 1. For every honest interval, its expected width at zero
is at least Ω/8. There exists an honest interval with width at most
2(1+t)Ω on every sample. Choose t = 4/√α for 0 < α ≤ 1/4.
The two clauses therefore determine the minimax worst expected width
up to constants depending only on confidence. Lean quantifies over
local directions directly to include Ω = 0.

This formulation treats finite known designs, including grids that
change with n. The continuous-design problem with unknown nuisance
functions requires separate assumptions. The grid calculation in the
paper is an application outside the Lean declaration.

Related work includes [Armstrong and Kolesár](https://arxiv.org/abs/1511.06028)
and [Kennedy et al.](https://arxiv.org/abs/2203.00837).

Bin Huang (@benny108). OpenAI Codex assisted with the mathematics,
Lean code, checks and writing.
