# Are All Finitely Generated Groups With EDT0L Word Problem Finite?

## Question

Let $G$ be a finitely generated group with finite symmetric generating set $X$, and let $\mathrm{WP}(G, X) := \{w \in X^* \mid \overline{w} = 1_G\}$ be its word problem. An *EDT0L system* (Extended Deterministic Table $0$-interaction Lindenmayer system) generates a language by applying sequences of endomorphisms (tables) over an extended alphabet starting from a start symbol and intersecting with terminal strings $X^*$.

**Conjecture B** (`arXiv:2505.20057v3`, Section 1; originally Conjecture 8.2 in Ciobanu–Elder–Ferov): If $G$ has an EDT0L word problem, must $G$ be **finite** (equivalently, must the groups with EDT0L word problem coincide with the groups having regular word problem)?

## Known

- **Regular and context-free baselines:** Anisimov proved that $\mathrm{WP}(G, X)$ is regular if and only if $G$ is finite; Muller and Schupp proved it is context-free if and only if $G$ is virtually free.
- **Progress in `arXiv:2505.20057v3` (Bishop, Elder, Evetts, Gallot, and Levine, 2025/2026):** The authors prove that having an EDT0L word problem is invariant under change of finite generating set (Proposition A) and closed under passing to finitely generated subgroups. They also prove that $\mathrm{WP}(\mathbb{Z})$ is not EDT0L (Theorem C), yielding the strong corollary that **every finitely generated group with EDT0L word problem must be a torsion group** (Theorem D).
- **Remaining gap:** Determining whether an *infinite* finitely generated torsion group can have an EDT0L word problem (Conjecture B) remains open.

From the abstract of arXiv:2505.20057: "We prove that the word problem for the infinite cyclic group is not EDT0L, and obtain as a corollary that a finitely generated group with EDT0L word problem must be torsion."

## Lean statement

Formalized in [SE966.lean](../../Boundless/Problems/Curated/SE966.lean) via:

- [`FinGenGroup`](../../Boundless/Problems/Curated/SE966.lean#L24-L40) representing a finitely generated group with finite symmetric generators;
- [`WordProblem`](../../Boundless/Problems/Curated/SE966.lean#L47-L48) and [`EDT0LSystem`](../../Boundless/Problems/Curated/SE966.lean#L52-L57) defining `InEDT0LLang` and `HasEDT0LWordProblem`;
- Target conjecture [`EDT0LWordProblemGroupsAreFinite`](../../Boundless/Problems/Curated/SE966.lean#L87-L88) (`HasEDT0LWordProblem G → IsFiniteGroup G`), together with sanity proof [`sanity_trivial_group_finite`](../../Boundless/Problems/Curated/SE966.lean#L99-L176).

## Sources

- Alex Bishop, Murray Elder, Alex Evetts, Paul Gallot, and Alex Levine, *On groups with EDT0L word problem*, [arXiv:2505.20057](https://arxiv.org/abs/2505.20057) (v3, January 2026 / *Int. J. Algebra Comput.* 2026, Abstract & Section 1 Conjecture B).
