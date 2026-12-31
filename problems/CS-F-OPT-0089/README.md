# Is the Slack Matrix Recognition Problem Solvable in Polynomial Time for 2-Level Polytopes?

## Question

Let $P = \operatorname{conv}(\{v_1, \dots, v_n\}) = \{x \in \mathbb{R}^d \mid Ax \le b,\; A^{=} x = b^{=}\}$ be a polytope with minimal vertex set $\{v_1, \dots, v_n\} \subseteq \mathbb{R}^d$, $A \in \mathbb{R}^{m \times d}$, and $b \in \mathbb{R}^m$. The *slack matrix* of $P$ with respect to this description is $S \in \mathbb{R}_+^{m \times n}$ with entries $S_{i,j} = b_i - A_i v_j$. A polytope $P$ is *$2$-level* if it admits a $0/1$-valued slack matrix $S \in \{0, 1\}^{m \times n}$.

Given a binary matrix $S \in \{0, 1\}^{m \times n}$, is there an algorithm running in time polynomial in $m$ and $n$ that decides whether $S$ is the slack matrix of a polytope?

> "Those two classes are special cases of $2$-level polytopes, for which we conjecture that the slack matrix recognition problem is polynomial-time solvable."
> "Conjecture 3. Given $S \in \{0, 1\}^{m \times n}$, there is an algorithm that is polynomial in $m, n$ which correctly determines if $S$ is the slack matrix of a polytope."
> — Manuel Aprile, Michele Conforti, Yuri Faenza, Samuel Fiorini, Tony Huynh, and Marco Macchia, *Slack matrices, $k$-products, and $2$-level polytopes* (`arXiv:2106.12829v1`, Abstract & Section 1).

The formalization in [TC1167.lean](../../Boundless/Problems/Curated/TC1167.lean) fixes the trivial-witness flaw in the submitted batch file by formalizing Section 1's exact polytope slack matrix predicate [`IsTwoLevelSlackMatrix`](../../Boundless/Problems/Curated/TC1167.lean#L147) via Mathlib's `convexHull ℝ` and `affineSpan ℝ`, a standalone deterministic one-tape Turing machine [`TM`](../../Boundless/Problems/Curated/TC1167.lean#L87) and [`InP`](../../Boundless/Problems/Curated/TC1167.lean#L116), prefix-free row-major matrix encoding [`encodeBinaryMatrix`](../../Boundless/Problems/Curated/TC1167.lean#L138), and the conjecture [`TwoLevelSlackRecognitionInP`](../../Boundless/Problems/Curated/TC1167.lean#L164), together with sanity proofs [`sanity_identity_2x2_is_two_level_slack`](../../Boundless/Problems/Curated/TC1167.lean#L169) and [`sanity_zero_2x2_not_two_level_slack`](../../Boundless/Problems/Curated/TC1167.lean#L264).

## Known

From the source abstract (arXiv:2106.12829):

> "In this paper, we study algorithmic questions concerning products of matrices and their consequences for recognition algorithms for polyhedra."


- By Gouveia, Grappe, Kaibel, Pashkovich, Robinson, and Thomas (2013), a nonnegative matrix $S \in \mathbb{R}_+^{m \times n}$ of rank $\ge 2$ is the slack matrix of a polytope if and only if $\operatorname{conv}(\operatorname{col}(S)) = \operatorname{aff}(\operatorname{col}(S)) \cap \mathbb{R}_+^m$; the complexity of general slack matrix recognition is equivalent to the polyhedral verification problem (Kaibel & Pfetsch) and remains open.
- Aprile, Conforti, Faenza, Fiorini, Huynh, and Macchia (`arXiv:2106.12829v1`, *Discrete Applied Mathematics* 354, 2024) gave polynomial-time algorithms for decomposing slack matrices via $k$-products (simplicial glued products of polytopes) and proved that slack matrix recognition is polynomial-time solvable for $2$-level matroid base polytopes and stable set polytopes of perfect graphs, while Conjecture 3 for all $2$-level polytopes remains open.

## Sources

- Manuel Aprile, Michele Conforti, Yuri Faenza, Samuel Fiorini, Tony Huynh, and Marco Macchia, *Slack matrices, $k$-products, and $2$-level polytopes*, `arXiv:2106.12829v1` [math.CO], 24 Jun 2021 (*Discrete Applied Mathematics* 354, 2024), https://arxiv.org/abs/2106.12829.
