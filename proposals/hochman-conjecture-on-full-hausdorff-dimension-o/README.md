# Hochman Conjecture on Full Hausdorff Dimension of Attractors of Uncountable Compact Families of Similarities

## Question

Let $G = \operatorname{Aff}(\mathbb{R})$ denote the group of similarities of the real line (maps $x \mapsto ax + b$ with $a \in \mathbb{R} \setminus \{0\}$, $b \in \mathbb{R}$), and let $S \subseteq G$ be the semigroup of strictly contracting similarities ($0 < |a| < 1$), endowed with the topology of uniform convergence on compact sets (equivalently, the subspace topology from $(\mathbb{R} \setminus \{0\}) \times \mathbb{R}$). Given a compact nonempty family $\Phi \subseteq S$, its unique nonempty compact *attractor* is the compact set $X \subseteq \mathbb{R}$ satisfying
$$X = \bigcup_{\phi \in \Phi} \phi(X).$$

If $\Phi \subseteq S$ is an **uncountable** compact family of contracting similarities whose attractor $X$ is not a single point (equivalently, $\Phi$ is not contained in a $1$-parameter subgroup/stabilizer semigroup of $G$), must the Hausdorff dimension of $X$ satisfy
$$\dim_H X = 1?$$

## Known

This problem is **Conjecture 1** in Michael Hochman, *Some problems on the boundary of fractal geometry and additive combinatorics* (`arXiv:1608.02711v3`, Section 1.1 and Abstract, June 2017). Two major partial results are proved in the same paper:
- **Theorem 1 (Section 7):** Conjecture 1 is implied by the classical exact-overlaps / freeness conjecture (**Conjecture 2**): if every finite family $\Phi_0 \subseteq S$ generating a free semigroup has $\dim_H X(\Phi_0) = \min\{1, s(\Phi_0)\}$, then every uncountable compact non-singleton $\Phi \subseteq S$ generates a set of full dimension $\dim_H X = 1$ (established via a Tits-like free-semigroup alternative, Proposition 4, showing some power $\Phi^k$ contains an infinite free subset).
- **Theorem 2:** Unconditionally, if $\Phi \subseteq S$ is compact, $\dim_H \Phi > 0$, and $X$ is not a single point, then $\dim_H X = 1$.

Hochman also highlights the stronger **Problem 1**, asking whether $\dim_H X = 1$ already holds for every *countably infinite* compact family $\Phi \subseteq S$ with non-singleton attractor $X$. Both Conjecture 1 and Problem 1 remain open through December 2026.

From the abstract of arXiv:1608.02711: "We conjecture that if $\Phi$ is uncountable and $X$ is not a singleton (equivalently, $\Phi$ is not contained in a 1-parameter semigroup) then $\dim X=1$."

## Lean statement

Formalized in [`FM574.lean`](../../Boundless/Problems/Curated/FM574.lean) as [`DriveCurated.Batch189.FM574.HochmanUncountableAttractorDimConjecture`](../../Boundless/Problems/Curated/FM574.lean#L54-L61), representing contracting similarities via [`applySim`](../../Boundless/Problems/Curated/FM574.lean#L36-L37) and [`IsContractingSim`](../../Boundless/Problems/Curated/FM574.lean#L41-L42), attractors via [`IsAttractor`](../../Boundless/Problems/Curated/FM574.lean#L46-L47), and Hausdorff dimension natively via Mathlib's `dimH` (`Mathlib.Topology.MetricSpace.HausdorffDimension`). Proved sanity theorems verify that fixed points generate singleton attractors ([`isAttractor_singleton_of_fixedPoint`](../../Boundless/Problems/Curated/FM574.lean#L63-L66)), $(1/2, 0)$ is a contracting similarity ([`half_isContractingSim`](../../Boundless/Problems/Curated/FM574.lean#L68-L73)), and singleton attractors have Hausdorff dimension $0 \neq 1$ ([`dimH_singleton_zero`](../../Boundless/Problems/Curated/FM574.lean#L75-L76), [`dimH_attractor_singleton_ne_one`](../../Boundless/Problems/Curated/FM574.lean#L78-L80)).

## Sources

- [Some problems on the boundary of fractal geometry and additive combinatorics (Michael Hochman, arXiv:1608.02711v3, June 2017)](https://arxiv.org/abs/1608.02711)
