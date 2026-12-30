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
The two clauses in modulusBounds therefore determine the minimax worst expected width
up to constants depending only on confidence. Lean quantifies over
local directions directly to include Ω = 0.

## Regional smoothness and the rate in OpenProblem

The second conjunct gives a direct width rate. smooth d contains all
effects bounded by one with pairwise differences at most d(i,j).
For example take the distance between sites raised to a Hölder
exponent β in (0,1]. weights μ G conditions on the positive-mass
region G. Choose a block B containing G. Set r = 1/√(n μ(B)) ≤ 1.
The geometry assumptions allow two regimes.

* B = G. No averaging bias is introduced, regardless of diameter.
* B is larger. Every cross distance d(i,j) for i in G and j in B
  is at most 3r. This bounds the change in the target on enlarging G.

D is nonnegative, zero on G, with pairwise differences bounded by d.
N contains all sites with D < r/2 and has at most four times the
mass of B. For metric d one may use distance to G. The tent
max(0,r/2-D) gives null expected length at least r/16. A weighted
block sum gives a uniformly honest interval of width at most 6(1+t)r.
The lower and upper statements concern the actual regional target.

For k consecutive sites on a uniform M-point grid with spacing 1/M,
take ℓ = max(k,ceil(M n^(-1/(2β+1)))) sites in an enclosing block.
Then r = √(M/(nℓ)). Writing b = n^(-1/(2β+1)), we have r ≤ b^β.
The r/2 neighborhood in the Hölder metric contains at most k+2Mb
sites. If ℓ>k, then ℓ/M ≤ 2b and (ℓ/M)^β ≤ 2√2 r.
Thus the two regimes give the smoothing and regional averaging rates.
Lean proves the general geometric implication. This particular grid
calculation is on paper. Unknown designs and observational confounding
are outside this experiment.

Related work includes [Armstrong and Kolesár](https://arxiv.org/abs/1511.06028)
and [Kennedy et al.](https://arxiv.org/abs/2203.00837).

Bin Huang (@benny108). OpenAI Codex assisted with the mathematics,
Lean code, checks and writing.
