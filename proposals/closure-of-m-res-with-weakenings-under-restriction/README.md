# Closure of M-Res with Weakenings under Restrictions

## Question

Is the QBF proof system Merge Resolution with weakenings ($\text{M-ResW}^{\exists\forall}$, or $\text{M-ResW}^{\exists}$) closed under existential restrictions — i.e., natural in the sense of Beame, Kautz, and Sabharwal (2004)? Formally, does there exist a polynomial $p$ such that for every false prenex CNF QBF $\Phi = Q.\varphi$ and every partial assignment $\rho$ to a subset of its existential variables, the shortest $\text{M-ResW}^{\exists\forall}$-refutation of the restricted formula $\Phi{\upharpoonright}_\rho$ has size at most $p(s)$, where $s$ is the shortest $\text{M-ResW}^{\exists\forall}$-refutation size of $\Phi$?

## Known

- Mahajan and Sood (`arXiv:2205.13428`, SAT 2022 / *LMCS* 20(3), 2024, Theorem 4.16) proved that base $\text{M-Res}$ and $\text{M-ResW}^{\forall}$ (strategy weakening only) are **not** closed under existential restrictions, using the $\mathsf{KBKF\text{-}lq\text{-}split}$ family restricted at existential variable $t = 0$.
- Existential clause weakening strictly strengthens the system: $\text{M-ResW}^{\exists}$ is strictly stronger than $\text{M-Res}$ (Theorem 4.2), $\text{M-ResW}^{\exists\forall}$ is strictly stronger than both $\text{M-ResW}^{\exists}$ and $\text{M-ResW}^{\forall}$ (Theorem 4.4), and even with both weakenings $\text{M-ResW}^{\exists\forall}$ remains p-simulated by $\text{eFrege}{+}\forall\text{red}$.
- Whether adding existential clause weakening ($\text{M-ResW}^{\exists}$) or both existential and universal strategy weakenings ($\text{M-ResW}^{\exists\forall}$) restores closure under existential restrictions remains open (highlighted in §5 of Mahajan and Sood as *"the most important open question about M-Res"*). Note that requiring a polynomial-size refutation of $\Phi{\upharpoonright}_\rho$ for *every* refutation $\pi$ of $\Phi$ (up to polynomial in $|\pi|$) is equivalent to the minimal-refutation formulation of Definition 2.3.

## mathematical formulation

Formalized in [SE953.lean](../../Boundless/Problems/Curated/SE953.lean) via:

- [`PrenexQBF`](../../Boundless/Problems/Curated/SE953.lean#L59-L61), [`PrenexQBF.Valid`](../../Boundless/Problems/Curated/SE953.lean#L64-L66), [`precedes`](../../Boundless/Problems/Curated/SE953.lean#L69-L72), and [`IsFalseQBF`](../../Boundless/Problems/Curated/SE953.lean#L95-L96) for prenex CNF QBFs with left-to-right prefix order and two-player game semantics;
- [`IsExistentialRestriction`](../../Boundless/Problems/Curated/SE953.lean#L102-L103) and [`restrictQBF`](../../Boundless/Problems/Curated/SE953.lean#L114-L116) modeling partial existential assignments $\Phi{\upharpoonright}_\rho$;
- [`MergeInstr`](../../Boundless/Problems/Curated/SE953.lean#L125-L128), [`MergeMap`](../../Boundless/Problems/Curated/SE953.lean#L131-L134), [`MergeMapConsistent`](../../Boundless/Problems/Curated/SE953.lean#L145-L146), [`MergeMapIso`](../../Boundless/Problems/Curated/SE953.lean#L154-L161), and [`combineMergeMaps`](../../Boundless/Problems/Curated/SE953.lean#L164-L167) capturing deterministic branching-program merge maps, consistency ($\triangleright\triangleleft$), and isomorphism ($\simeq$);
- [`MResWEAStep`](../../Boundless/Problems/Curated/SE953.lean#L175-L229) and [`MResWEARefutation`](../../Boundless/Problems/Curated/SE953.lean#L232-L235) formalizing $\text{M-ResW}^{\exists\forall}$ derivations (Definitions 2.6–2.10 and §4.1);
- [`MResWClosureUnderRestrictions`](../../Boundless/Problems/Curated/SE953.lean#L239-L247) asserting polynomial-size closure under existential restrictions (line count is polynomially equivalent to bit-size per Definition 2.10).
- Sanity proofs establish [`emptyMatrix_no_refutation`](../../Boundless/Problems/Curated/SE953.lean#L252-L270), [`trueExistQBF_not_false`](../../Boundless/Problems/Curated/SE953.lean#L277-L279), [`toyFalseQBF_isFalse`](../../Boundless/Problems/Curated/SE953.lean#L301-L302), and an explicit branching 3-line refutation [`toyFalseQBF_refutation`](../../Boundless/Problems/Curated/SE953.lean#L305-L388).

## Sources

- Meena Mahajan and Gaurav Sood, *QBF Merge Resolution is powerful but unnatural*, SAT 2022 / *Logical Methods in Computer Science* 20(3) (2024), [arXiv:2205.13428](https://arxiv.org/abs/2205.13428) (Abstract & Section 5).
