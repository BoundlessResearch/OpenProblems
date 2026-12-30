# Separation of Dynamic First-Order Logic and Dynamic Conjunctive Queries

## Question

In the Patnaik–Immerman descriptive dynamic complexity framework with arbitrary relational schemas, arbitrary auxiliary relations, single-tuple insertions and deletions, and arbitrary initialization mappings, are the upper dynamic conjunctive query fragments distinct? Specifically (Zeume and Schwentick, *ICDT 2014* / *JCSS 2017*, `arXiv:1704.01286`), does either strict separation $\mathsf{DynCQ} \subsetneq \mathsf{DynCQ}^\neg$ or $\mathsf{DynCQ}^\neg \subsetneq \mathsf{DynFO}$ hold?

## Known

- Zeume and Schwentick (`arXiv:1704.01286`, Abstract & Section 3) organized dynamic extensions of conjunctive queries under single-tuple updates and arbitrary initialization into five canonical fragments: (1) $\mathsf{DynFO}$ (arbitrary quantification and atomic negation), (2) $\mathsf{DynCQ}^\neg = \mathsf{DynUCQ}^\neg = \mathsf{Dyn}\exists^*\mathsf{FO} = \mathsf{Dyn}\forall^*\mathsf{FO}$ (Theorem 3.1), (3) $\mathsf{DynCQ} = \mathsf{DynUCQ}$ (Theorem 3.2), (4) $\mathsf{DynProp} = \mathsf{DynPropUCQ}^\neg = \mathsf{DynPropCQ}^\neg = \mathsf{DynPropUCQ}$ (Theorem 3.4), and (5) $\mathsf{DynPropCQ}$.
- The lower fragments are strictly separated: $\mathsf{DynPropCQ} \subsetneq \mathsf{DynProp} \subsetneq \mathsf{DynCQ}$ (Theorem 3.11), proved using the non-empty-set query $\exists x\,U(x)$ and the inclusion $\mathsf{DynQF} \subseteq \mathsf{DynCQ}$ (Theorem 3.12).
- Moreover, every statically first-order definable query lies in $\mathsf{DynCQ}^\neg$ (Corollary 5.2, via non-recursive $\mathsf{Dyn}\exists^1\mathsf{FO}$, Theorem 5.1), and $\Delta$-semantics collapses $\Delta\text{-}\mathsf{DynCQ} = \Delta\text{-}\mathsf{DynCQ}^\neg = \mathsf{DynUCQ}^\neg$ (Theorems 4.1–4.2).
- However, whether the three upper classes $\mathsf{DynCQ}$, $\mathsf{DynCQ}^\neg$, and $\mathsf{DynFO}$ differ—that is, whether $\mathsf{DynCQ} \ne \mathsf{DynCQ}^\neg$ or $\mathsf{DynCQ}^\neg \ne \mathsf{DynFO}$—remains open (Abstract & Section 6).

From the abstract of arXiv:1704.01286: "While fragments (3), (4) and (5) can be separated, it remains open whether fragments (1), (2) and (3) are actually different."

## Lean statement

Formalized in [DB955.lean](../../Boundless/Problems/Curated/DB955.lean) via:

- [`Schema`](../../Boundless/Problems/Curated/DB955.lean#L50), [`Struct`](../../Boundless/Problems/Curated/DB955.lean#L56-L57), [`RelSym`](../../Boundless/Problems/Curated/DB955.lean#L60-L62), [`FOFormula`](../../Boundless/Problems/Curated/DB955.lean#L71-L79), and [`evalFO`](../../Boundless/Problems/Curated/DB955.lean#L93-L101) modeling arbitrary-arity relational schemas, finite structures over `Fin n`, and first-order formulas over $\sigma_{\mathrm{in}} \cup \sigma_{\mathrm{aux}}$;
- [`PosCQ`](../../Boundless/Problems/Curated/DB955.lean#L114-L116), [`ExistsNegCQ`](../../Boundless/Problems/Curated/DB955.lean#L134-L136), and [`Fragment`](../../Boundless/Problems/Curated/DB955.lean#L140-L144) capturing Fragments (1) `.fo` ($\mathsf{DynFO}$), (2) `.existsNegCQ` ($\mathsf{DynCQ}^\neg$), and (3) `.posCQ` ($\mathsf{DynCQ}$);
- [`Modif`](../../Boundless/Problems/Curated/DB955.lean#L157-L159), [`applyModif`](../../Boundless/Problems/Curated/DB955.lean#L162-L166), [`UpdateProgram`](../../Boundless/Problems/Curated/DB955.lean#L180-L182), [`stepProgram`](../../Boundless/Problems/Curated/DB955.lean#L191-L200), [`DynamicQuery`](../../Boundless/Problems/Curated/DB955.lean#L210-L213), and [`MaintainsIn`](../../Boundless/Problems/Curated/DB955.lean#L220-L227) formalizing single-tuple insertions/deletions, arbitrary finite auxiliary schemas with designated output predicate `0`, and arbitrary initialization (§2 Definitions 1–3);
- [`DynamicCQSeparation`](../../Boundless/Problems/Curated/DB955.lean#L234-L236) asserting `(MaintainsIn .fo ≠ MaintainsIn .existsNegCQ) ∨ (MaintainsIn .existsNegCQ ≠ MaintainsIn .posCQ)`.
- Sanity theorems verify syntactic monotonicity ([`posCQ_imp_existsNegCQ`](../../Boundless/Problems/Curated/DB955.lean#L252-L262), [`existsNegCQ_imp_fo`](../../Boundless/Problems/Curated/DB955.lean#L265-L267)), class inclusions ([`maintainsIn_posCQ_subset_existsNegCQ`](../../Boundless/Problems/Curated/DB955.lean#L270-L275), [`maintainsIn_existsNegCQ_subset_fo`](../../Boundless/Problems/Curated/DB955.lean#L278-L281)), and a concrete $\mathsf{DynCQ}^\neg$ program maintaining $\exists x\, U(x)$ ([`unaryNonEmptyQuery_in_existsNegCQ`](../../Boundless/Problems/Curated/DB955.lean#L370-L381)).

## Sources

- Thomas Zeume and Thomas Schwentick, *Dynamic Conjunctive Queries*, ICDT 2014 / *Journal of Computer and System Sciences* 88 (2017), [arXiv:1704.01286](https://arxiv.org/abs/1704.01286) (Abstract, Sections 2–3, and Section 6).
