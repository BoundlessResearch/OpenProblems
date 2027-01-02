# A uniform bound for selfish routing on series-parallel networks

**Han Wu** · [CS-B-ROUT-0059](https://boundlessresearch.github.io/OpenProblems/#/p/CS-B-ROUT-0059) · Partial result

**Theorem.** On every finite two-terminal series-parallel network with nonnegative affine latencies, the planner can fix a delay schedule for each road before learning the demand. At every positive demand a user equilibrium exists. Every such equilibrium has total travel time, including all added delays, at most

$$
\frac{1331}{1000}=\frac43-\frac7{3000}
$$

times the minimum total travel time at the same demand under the original latencies. Each modified latency is nondecreasing, dominates the original latency and depends only on the load on that road. The schedules can depend on the network. The bound is uniform in the network, the latency coefficients and the demand.

Christodoulou, Mehlhorn and Pyrga establish a strict improvement on parallel links and [ask about series-parallel and general networks](https://arxiv.org/pdf/1202.2877v2#page=4). The theorem answers the series-parallel question under [their equation (1)](https://arxiv.org/pdf/1202.2877v2#page=3). The question of a uniform improvement for unrestricted networks remains open here.

## Scope of the Lean statement

[Proof.lean](Proof.lean) gives the model and `RoutingSP.SeriesParallelClaim` at the start of the file. The final theorem is `RoutingSP.series_parallel`. A route is a path between the two terminals. A single road generates one route. A series composition takes all pairs of routes, and a parallel composition takes their disjoint union. Both operations use disjoint road sets. The proof works directly with these route incidences.

The paper prices a deviation after a vanishing amount of traffic switches paths. A shared road keeps its load. A newly entered road is priced at its right limit. The catalogue's `IsEquilibrium` prices the alternative at current loads. For example, a newly entered road may cost $1/2$ at the current load and $1$ immediately above it. The paper uses $1$ in that comparison. This distinction matters for the delay schedules below. The catalogue’s `whole` target is separate.

## Construction

Write $f$ for the vector of road loads, $\ell_e(x)=a_ex+b_e$ for the original latency, and

$$
A(f)=\sum_e a_e f_e^2,\qquad B(f)=\sum_e b_e f_e,\qquad C(f)=A(f)+B(f).
$$

If a route is identically free, keep all latencies unchanged. At equilibrium any used route must then cost zero. Otherwise set $L=1.08$, $\delta=10^{-7}$ and $\tau(x)=\eta x/(1+x)$ for $x\ge0$. Choose $\eta>0$ so that for every feasible road load $z$ at demand $r>0$,

$$
\sum_e u_e\tau(w_e)\le\delta C(z) \quad\text{whenever}\quad 0\le u_e,w_e\le 2r.
$$

To see that one choice suffices, pick a road with $a_e+b_e>0$ on each route. Let $m$ be the smallest selected sum, $N$ the number of routes and $D$ the number of roads. Some route carries at least $r/N$. Its selected road alone implies $C(z)\ge m r^2/[N^2(1+2r)]$. The delay sum is at most $4D\eta r^2/(1+2r)$, so take $\eta=\delta m/(4DN^2)$.

Consider reference equilibrium loads $v$ at all demands under the strictly increasing latencies $d_e=\ell_e+\tau$. Retain those satisfying $A(v)\le6B(v)$. Set

$$
M_e(x)=\tau(Lx)+\sup\Big(\{\ell_e(x)\}\cup
\{\ell_e(v_e)\mid v\text{ retained},\ v_e<Lx\}\Big).
$$

A reference load sets a floor on travel time once the road carries more than $v_e/L$. The strict cutoff keeps the lower price at equality. This gives nondecreasing schedules, left continuous at positive loads, with $\ell_e(x)\le M_e(x)\le d_e(Lx)$. The upper bound follows from monotonicity of $\ell_e$. Left continuity follows because every reference offer available at $x>0$ is already available just below $x$.

Minimize the sum of integrated modified latencies on the compact simplex of path flows. The potential is continuous. Moving a small amount of flow from a used path to an alternative leaves shared roads unchanged. The one-sided derivative is the sum of right limits on roads entered less the sum of current latencies on roads left. It is nonnegative at a minimizer. This proves existence under equation (1), and the same argument gives the ordinary reference equilibria. The Lean lemmas `exists_ue` and `equation_one_iff` establish existence and the equivalence of the switch test with the whole-path limit.

## Why the network matters

Fix any modified equilibrium $f$ at demand $r$. For every retained reference load $v$ at demand $R$, the comparison is componentwise.

$$
Lr\le R\ \Longrightarrow\ Lf\le v,\qquad
Lr>R\ \Longrightarrow\ Lf\ge v.
$$

Compare the modified flow with the reference path flow divided by $L$, keeping the reference prices $d_e(v_e)$ fixed. A road carrying more than its scaled reference load has a paid price strictly above its reference price, by the offer rule and strict increase of $\tau$. On a road at or below its scaled load, the entry price is at most its reference price, by the continuous upper bound $d_e(Lx)$.

The induction also shows that in a subnetwork carrying strictly more mass than the scaled reference, every road on every used modified path has strictly more flow than in the scaled reference. The claim holds for one road. In series, project both flows onto each component. A traveler can switch within one component while keeping the rest of the path fixed. In parallel, suppose one branch has excess mass and another has at most its scaled mass with positive reference traffic. A used path in the first costs strictly more than its reference price. A reference path in the second can be entered for at most its reference price. Since the second path minimizes reference cost, a traveler could strictly reduce travel time by switching. Thus if any branch has excess mass, all other branches either have excess mass or are empty under both flows. This proves the induction. The same comparison with strictly increasing reference latencies on both sides orders reference loads by demand.

A second property lets us subtract flows. Whenever a signed path flow has nonnegative road loads, a nonnegative path flow realizes those loads with the same total mass. In parallel apply the property to each branch. In series the two resulting marginal flows have equal mass. Couple them by their product divided by this mass, using zero when the mass vanishes. Both properties are proved in `SP.ok`.

## Accounting for added delays

Let $F=\sum_e f_e M_e(f_e)$ and $Z=C(z)$ for an arbitrary feasible comparator $z$ at demand $r$. Consider a positive premium $p_e=M_e(f_e)-\tau(Lf_e)-\ell_e(f_e)$. Choose a retained offer capturing more than $0.9p_e$ above $\ell_e(f_e)$. Then $f_e<v_e<Lf_e$ and

$$
f_e p_e\le\frac{10}{9}a_ef_e(v_e-f_e)
\le\frac{10}{9}\frac{8}{108}a_ev_e^2\le0.09a_ev_e^2.
$$

Every selected offer comes from demand below $Lr$ by the load comparison. The selected reference of greatest demand therefore dominates every witness, road by road, and is itself bounded by $Lf$. Calling it $v$, total premium expenditure is at most $0.09A(v)\le0.54B(v)\le0.6B(f)$. If there are no positive premiums the bound holds directly. Adding the small delay gives

$$
A(f)\le F\le A(f)+1.6B(f)+\delta Z.
$$

Any used modified path costs at most the cost of any path at the upper prices $d_e(Lf_e)$. Average over the equilibrium paths and sum over a comparison flow $w$ of demand $tr$, where $0\le t\le2$. The delay budget gives

$$
tF\le\sum_e w_e\ell_e(Lf_e)+\delta Z.
$$

## The comparison at twice the demand

Take the reference load $v$ at demand $2r$ and set $W=C(v/2)$. Its equilibrium inequality against $2z$ gives $(v-2z)\cdot d(v)\le0$. Since
$2(W-Z)+A(v-2z)/2=(v-2z)\cdot\ell(v)\le\delta Z$,
we have $W\le(1+\delta)Z$.

**If the reference is retained**, the load comparison gives $Lf\le v$. The subtraction property realizes $w=v-Lf$ at demand $0.92r$. Applying the preceding bound to $w$ and using $A(v-Lf)\ge0$ yields

$$
0.92 F+0.5832 A(f)+1.08 B(f)\le 2W+\delta Z.
$$

The premium bound then gives $1.5032F\le(2+3.5832\delta)Z$.

**Otherwise**, use $w=v$ directly. Expanding $A(2v-3f)\ge0$ gives
$2F\le B(v)+0.36A(v)+0.81A(f)+\delta Z$.
Now $A(v)>6B(v)$ implies $B(v)+0.36A(v)\le1.58W$. Hence $1.19F\le1.58W+\delta Z$.

Both inequalities imply $F\le1.331Z$. The proof compares costs directly, so it also covers a zero optimum. All numerical constants in `retained` and `unretained` are rational.

## Related work and verification

[Wang, Yeh and Chen](https://doi.org/10.4230/LIPIcs.ISAAC.2016.61) study step charges on parallel links. [Christodoulou et al.](https://arxiv.org/abs/2507.07915) study predictions of demand on parallel links. Here the schedules require no prediction and cover every finite series and parallel composition. [Cominetti, Dose and Scarsini](https://arxiv.org/abs/2308.00434) study how equilibrium loads change with demand. The load comparison used here also changes the latency schedule, from the continuous reference costs to the modified costs with possible jumps.

Use Lean 4.36.0 and Mathlib v4.36.0 in the [Boundless Research repository](https://github.com/BoundlessResearch/OpenProblems). If the catalogue module is absent from the checkout, the repository stores its exact source in the problem JSON. From the repository root with dependencies installed, run

```sh
python3 - <<'PY'
import json
from pathlib import Path
from tools.prepare_comparator import hydrate_module_tree
p = Path("site/data/p")
d = json.loads((p / "CS-B-ROUT-0059.json").read_text(encoding="utf-8"))
hydrate_module_tree(d["formal"]["module"], d["leanSources"], Path.cwd(), p.resolve())
PY
lake build Boundless.Problems.Curated.CoordinationMechanismsPoA
python3 tools/br_github.py check proofs/CS-B-ROUT-0059/Proof.lean
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Han Wu is the human contributor. OpenAI Codex assisted with the mathematical argument, Lean formalization, literature search, verification and exposition.
