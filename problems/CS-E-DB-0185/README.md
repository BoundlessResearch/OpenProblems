# Open-World Certain and Possible Answers in Fragments of Bag Relational Algebra

## Question

In an incomplete bag database $D$ containing constants and marked nulls, the **open-world semantics** $\llbracket D \rrbracket_{\mathrm{OWA}}$ consists of all complete bag databases $D'$ obtained by applying a valuation $v$ (mapping nulls to constants) to $D$ and optionally adding arbitrary extra tuples. For a bag relational algebra query $q$ and a tuple of constants $\bar{a}$, the bag analogues of **certain** and **possible** answers are the minimum and maximum multiplicities of $\bar{a}$ across all possible worlds:
$$\min_{\mathrm{OWA}}(\bar{a}, q, D) = \min_{D' \in \llbracket D \rrbracket_{\mathrm{OWA}}} \#(\bar{a}, q(D')), \qquad \max_{\mathrm{OWA}}(\bar{a}, q, D) = \max_{D' \in \llbracket D \rrbracket_{\mathrm{OWA}}} \#(\bar{a}, q(D')).$$

Consider the fragments of bag relational algebra formed by subsets of the standard bag operators: selection ($\sigma$), projection ($\pi$), Cartesian product ($\times$), additive union ($\uplus$), max-union ($\cup$), min-intersection ($\cap$), duplicate elimination ($\varepsilon$), and monus/difference ($-$).

**Open Problem (Console, Guagliardo, and Libkin, ICDT 2019, Section 6):** Establish a complete classification of the data complexity of computing certain and possible answers ($\min_{\mathrm{OWA}}$ and $\max_{\mathrm{OWA}}$) across the fragments of bag relational algebra under the open-world assumption.

## Known

From the source abstract (DOI:10.4230/LIPIcs.ICDT.2019.8):

> "While all relational database systems are based on the bag data model, much of theoretical research still views relations as sets."


- **Complete closed-world classification:** Console, Guagliardo, and Libkin (ICDT 2019; *Information Systems* 105, 2020/2022) completely classified both the expressive power of fragments of bag relational algebra and the data complexity of computing certain and possible answers under the **closed-world assumption** (CWA), establishing a dichotomy for certain answers between efficient naive evaluation and intractability (NP-complete, coNP-complete, or DP-complete depending on the decision formulation).
- **Open-world landscape:** For full bag relational algebra, open-world certain answering is undecidable (as in first-order set relational algebra). While monotonic positive fragments behave well for $\min_{\mathrm{OWA}}$, the exact boundary between tractability, coNP/NP/DP-completeness, and undecidability across intermediate fragments (such as those combining duplicate elimination, max-union, min-intersection, or restricted difference/inequality) under the open-world assumption remains open.
- **Lean 4 formalization note:** Staged prose-only; the batch's `DB1131_OpenWorldBagCertainAnswers` restricted `PosBagRA` to only `{base, selectEq, addUnion}` (for which open-world certain answers are trivially computable in polynomial time, omitting projection, join/product, max-union, min-intersection, and duplicate elimination) and parameterized over free uninterpreted functions `encodeInst` and `instSize`.

## Sources

- Marco Console, Paolo Guagliardo, and Leonid Libkin, *Fragments of Bag Relational Algebra: Expressiveness and Certain Answers*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs Vol. 127, Article 8, pp. 8:1–8:16, [`LIPIcs.ICDT.2019.8`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol127-icdt2019/LIPIcs.ICDT.2019.8/LIPIcs.ICDT.2019.8.pdf) (Section 6 Conclusions, p. 8:14).
- Marco Console, Paolo Guagliardo, and Leonid Libkin, *Fragments of bag relational algebra: Expressiveness and certain answers*, *Information Systems* 105 (2022), 101604, [`doi:10.1016/j.is.2020.101604`](https://doi.org/10.1016/j.is.2020.101604).
