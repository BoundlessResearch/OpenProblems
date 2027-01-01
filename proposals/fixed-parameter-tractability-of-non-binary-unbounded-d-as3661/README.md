# Fixed-Parameter Tractability of Non-Binary Unbounded-Domain CSPs with Monotone Maps and Bounded Projected Grid-Rank

## Question

In the unbounded-domain constraint satisfaction problem $\mathrm{udCSP}(\Gamma, \mathcal{M})$ parameterized by the number of variables $k$, constraints over an unbounded ordered domain $D$ are specified via a finite base constraint language $\Gamma$ over a finite set $B$ together with a family $\mathcal{M}$ of unary maps $D \to B$. For monotone unary maps $\mathcal{M} = \mathrm{Mo}$, Jonsson, Lagerkvist, de Vlas, and Wahlstrom (arXiv:2508.16389v1; ICALP 2026) establish an algebraic framework via ordered polymorphisms and identify the connector polymorphism as the structural boundary: its absence implies that $\mathrm{udCSP}(\Gamma, \mathrm{Mo})$ defines all permutations and is $\mathrm{W}[1]$-hard, while for binary constraint languages $\Gamma$ its presence implies bounded twin-width and fixed-parameter tractability (FPT) in $k$. For non-binary languages $\Gamma$ of arity $r \ge 3$, where standard twin-width does not apply, the connector polymorphism coincides with bounded projected grid-rank. Determine whether $\mathrm{udCSP}(\Gamma, \mathrm{Mo})$ parameterized by the number of variables $k$ is FPT for every non-binary finite base language $\Gamma$ with bounded projected grid-rank, or exhibit a higher-arity language $\Gamma$ possessing the connector polymorphism for which $\mathrm{udCSP}(\Gamma, \mathrm{Mo})$ is $\mathrm{W}[1]$-hard.

## Known

Unbounded-domain CSPs with few variables unify the algorithmic upper bounds and W[1]-hardness lower bounds for MinCSP and multiway cut problems. Settling the non-binary FPT question would determine whether bounded projected grid-rank serves as a true higher-arity generalization of twin-width for parameterized constraint satisfaction.

As stated in the primary source: "For non-binary languages, where twin-width does not apply, the polymorphism coincides with a notion of bounded projected grid-rank; however, we leave the FPT question for this case open."

## Sources

- [Going Beyond Twin-width? CSPs with Unbounded Domain and Few Variables (arXiv:2508.16389)](https://arxiv.org/abs/2508.16389)
