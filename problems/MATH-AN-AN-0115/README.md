# Removing the Smoothness Hypothesis in the Coarse-Variation Topological-Entropy Bound on Compact Surfaces

## Question

For a continuous path $\gamma : [0, 1] \to S$ in a compact metric space $(S, d)$ and $\epsilon > 0$, let the $\epsilon$-length (coarse variation) $V_\epsilon(\gamma)$ be the maximum integer $m$ such that $[0, 1]$ contains $m$ pairwise disjoint subintervals whose images under $\gamma$ each have diameter at least $\epsilon$.

Let $f : S \to S$ be a homeomorphism of a compact surface $S$, let $\alpha \subset S$ be an embedded arc, and let $\epsilon > 0$. Does it always hold that
$$\limsup_{n\to\infty} \frac{1}{n} \log V_\epsilon\bigl(f^n(\alpha)\bigr) \le h(f),$$
where $h(f)$ is the topological entropy of $f$?

## Known

Juliette Bavard, Danny Calegari, and Alden Walker (*Entropy and Translation Length in the Ray Graph*, arXiv:2609.17879v1, Sept 2026) prove that every $C^\infty$ diffeomorphism $f$ of $S^2$ fixing $\infty$ and preserving a Cantor set $K \subset \mathbb{R}^2$ satisfies $\tau(\gamma) \le h(f)/\log 2$, where $\tau(\gamma)$ is the translation length in the ray graph $\mathscr{R}$ of $\mathbb{R}^2 \setminus K$ (Theorem A).

Smoothness enters Theorem A only through Yomdin's theorem (bounding $\limsup_{n\to\infty} \frac{1}{n}\log \operatorname{length}(f^n(\alpha)) \le h(f)$, combined with the triangle inequality $V_\varepsilon(\gamma) \le \operatorname{length}(\gamma)/\varepsilon$), which fails below $C^\infty$ due to Misiurewicz's tiny-wiggle examples; however, Misiurewicz wiggles are invisible at coarse scale $\epsilon > 0$. In Section 1 (*Smoothness*), Bavard, Calegari, and Walker pose this Conjecture and prove Theorem B conditionally: *"Let $f$ be a homeomorphism of a compact surface $S$, let $\alpha \subset S$ be an arc, and let $\epsilon > 0$. Then $\limsup_{n\to\infty} \frac{1}{n} \log V_\epsilon(f^n(\alpha)) \le h(f)$."* If true, Theorem B upgrades Theorem A to $\tau(\gamma) \le h(\gamma)/\log 2$ for all homeomorphisms in $\operatorname{Mod}(\mathbb{R}^2 \setminus K)$.

## Lean statement

Re-formalized faithfully from the primary source in `Statement.lean` as `DriveCurated.Batch175.FM547.BavardCalegariWalkerConjecture`. Models a closed (compact boundaryless) metric 2-manifold (`ChartedSpace (EuclideanSpace ℝ (Fin 2)) S`, `CompactSpace S`), embedded `Arc S`, coarse variation `epsLength` via pairwise disjoint closed subintervals of image diameter `≥ ε`, and Bowen–Dinaburg `topologicalEntropy` via `(n, δ)`-separated finite subsets in `ENNReal` (`[0, ∞]`), with five proved sanity lemmas (`hasCoarseVariation_zero`, `epsLength_const`, `isSeparated_zero_card_le_one`, `isSeparated_refl_iff`, `sepCard_refl_const`). Compiles cleanly under Lean 4 / Mathlib `v4.36.0`.

## Sources

- [Entropy and Translation Length in the Ray Graph (Bavard, Calegari, and Walker, 2026)](https://arxiv.org/abs/2609.17879)
