# Decidability of Set Decipherability for Two-Sided Directed Figure m-Codes

## Question

A *directed figure* over a finite non-empty alphabet $\Sigma$ is a quadruple $x = (D_x, b_x, e_x, \ell_x)$ considered up to $\mathbb{Z}^2$-translation, where $D_x \subseteq \mathbb{Z}^2$ is a finite domain, $\ell_x : D_x \to \Sigma$ is a labelling, $b_x, e_x \in \mathbb{Z}^2$ are start and end points, and $\operatorname{tran}(x) = e_x - b_x$ is the translation vector (`arXiv:1604.02167v3`, Definition 1). Given an associative merging function $m : \Sigma \times \Sigma \to \Sigma$, the *$m$-catenation* $x \circ_m y$ translates $y$ so its start point coincides with $e_x$ and merges overlapping cells via $m$ (Definition 3).

A finite non-empty code $X = \{x_1, \dots, x_k\} \subseteq \Sigma^\diamond \setminus \{\varepsilon\}$ is *set decipherable* (an *SD $m$-code*, Definition 7) if whenever two sequences satisfy
$$x_{i_1} \circ_m \cdots \circ_m x_{i_r} = x_{j_1} \circ_m \cdots \circ_m x_{j_s}$$
(up to translation), we have equality of sets $\{x_{i_1}, \dots, x_{i_r}\} = \{x_{j_1}, \dots, x_{j_s}\}$. Code $X$ is *two-sided* (Definition 9) if there exist integers $\alpha_1, \dots, \alpha_k \ge 0$, not all zero, such that $\sum_{i=1}^k \alpha_i \operatorname{tran}(x_i) = (0, 0)$ (equivalently, the translation vectors do not lie inside any open half-plane).

Is it decidable whether a given two-sided code $X$ over $\Sigma$ (and associative merging function $m$) is an **SD $m$-code** — both in the general two-sided case (**Section 4.3, Row 4**) and when all translation vectors in $X$ are parallel (**Section 4.3, Row 6**)?

## Known

From the source abstract (arXiv:1604.02167):

> "Codes with various kinds of decipherability, weaker than the usual unique decipherability, have been studied since multiset decipherability was introduced in mid-1980s."


- **Complete classification except two open cells (`arXiv:1604.02167v3`, Section 4.3 Table & Section 5):** Włodzimierz Moczurad (*DMTCS* 19:1, 2017) determines decidability vs. undecidability for all other combinations across unique (UD), multiset (MSD), numeric (ND), and set (SD) decipherability, merging vs. non-merging catenation, and one-sided vs. two-sided vs. parallel two-sided geometry:
  - **One-sided codes & $m$-codes (all four kinds UD, MSD, ND, SD):** decidable (Theorem 2).
  - **Two-sided non-merging codes (all four kinds):** undecidable.
  - **Two-sided parallel non-merging codes (all four kinds):** decidable (Theorem 3).
  - **Two-sided UD, MSD, and ND $m$-codes (general and parallel):** decidable trivially, because by Theorem 1 **no** two-sided code can be an ND $m$-code (hence neither MSD nor UD): repeating a zero-translation combination creates equal $m$-catenated powers $x^p = x^q$ ($p \ne q$) over a finite domain and alphabet.
- **Why SD $m$-codes are non-trivial (`arXiv:1604.02167v3`, Section 5):** Although $x^p = x^q$ destroys length/multiset/sequence decipherability, both powers use the same underlying set of codewords, so two-sided SD $m$-codes *can* exist alongside two-sided non-SD $m$-codes — leaving Cases 4 and 6 as the only two open entries in Section 4.3.

## Lean statement

Formalized in [SE965.lean](../../Boundless/Problems/Curated/SE965.lean) via:

- A standalone unbounded-tape deterministic one-tape Turing machine ([`TM`](../../Boundless/Problems/Curated/SE965.lean#L93-L99), [`run`](../../Boundless/Problems/Curated/SE965.lean#L102-L109), [`DecidableLang`](../../Boundless/Problems/Curated/SE965.lean#L118-L121));
- Canonical sorted non-empty directed figures [`DirectedFigure`](../../Boundless/Problems/Curated/SE965.lean#L282-L287), translation-invariant equality [`SemEq`](../../Boundless/Problems/Curated/SE965.lean#L307-L308), and associative $m$-catenation [`mCatSem`](../../Boundless/Problems/Curated/SE965.lean#L312-L321) / [`mCatSeq`](../../Boundless/Problems/Curated/SE965.lean#L324-L326);
- [`TwoSidedMCodeInst`](../../Boundless/Problems/Curated/SE965.lean#L332-L343) enforcing associative merge function `merge`, pairwise distinct non-empty figures, and Definition 9 two-sidedness (`∃ α ≠ 0, ∑ αᵢ tran(xᵢ) = (0, 0)`), together with prefix-free binary encoding [`encodeTwoSidedInst`](../../Boundless/Problems/Curated/SE965.lean#L392-L396) binding `merge` directly into the input;
- [`TwoSidedSDMCodeDecidable`](../../Boundless/Problems/Curated/SE965.lean#L437-L438) (Case 4) and [`TwoSidedParallelSDMCodeDecidable`](../../Boundless/Problems/Curated/SE965.lean#L445-L446) (Case 6).
- Sanity theorems prove [`encodeTwoSidedInst_injective`](../../Boundless/Problems/Curated/SE965.lean#L398-L419) and verify [`singletonZeroFigInst_isSDMCode`](../../Boundless/Problems/Curated/SE965.lean#L473-L482) / [`singletonZeroFigInst_parallel`](../../Boundless/Problems/Curated/SE965.lean#L484-L486).

## Sources

- Włodzimierz Moczurad, *Decidability of multiset, set and numerically decipherable directed figure codes*, Discrete Mathematics & Theoretical Computer Science 19:1 (2017) / [arXiv:1604.02167](https://arxiv.org/abs/1604.02167) (v3, May 2017, Definitions 1, 3, 7, 9, Section 4.3 & Section 5).
