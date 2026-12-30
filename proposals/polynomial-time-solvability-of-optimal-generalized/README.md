# Polynomial-Time Solvability of Optimal Generalized Binary Split Trees

## Question

Given an ordered set $K = \{0, \dots, n - 1\}$ of $n$ keys and non-negative query weights $w : K \to \mathbb{N}$ (or probabilities), can a minimum-cost **generalized binary split tree (GBST)**—or, in decision form, a GBST of search cost at most a given budget $B$—be computed in deterministic polynomial time ($\mathsf{GBSPLIT} \in \mathsf{P}$)?

## Known

- A generalized binary split tree (`arXiv:1901.03783v4`, §§1–2) stores two keys at each node $N$: an equality-test key $e_N \in K$ and a split key $s_N \in K$. A search for $v \in K$ halts if $v = e_N$, and otherwise recurses left ($v < s_N$) or right ($v \ge s_N$). Every key must terminate at its unique equality-test node, and the cost is the total weighted number of nodes visited.
- Huang and Wong (*Acta Informatica* 1984) proposed an $O(n^5)$-time dynamic-programming algorithm for $\mathsf{GBSPLIT}$. Chrobak, Golin, Munro, and Young (*Acta Informatica* 59(6):687–708, 2022; `arXiv:1901.03783v4`, Theorem 1 & Section 2) refuted Huang and Wong's algorithm and recurrence by showing that their $O(n^3)$ HW-subproblems $(I, h)$ violate optimal substructure.
- Related restricted models are known to lie in $\mathsf{P}$: binary split trees (where $e_N$ must be a most frequent key reaching $N$) in $O(n^5)$ time, two-way comparison search trees ($\mathsf{2WCST}$) in $O(n^4)$ time (Anderson et al. 2002; Chrobak et al. *ACM TALG* 2021), and two-way comparison decision trees ($\mathsf{2WDT}$) in $O(n^4)$ time (Chrobak and Young, *WADS 2023* / *ACM Transactions on Algorithms* 2025, `arXiv:2302.09692`), which explicitly confirms that $\mathsf{GBSPLIT}$ itself remains open.

From the abstract of arXiv:1901.03783: "Thus, it remains open whether such trees can be computed in polynomial time."

## Lean statement

Formalized in [DB961.lean](../../Boundless/Problems/Curated/DB961.lean) via:

- [`TM`](../../Boundless/Problems/Curated/DB961.lean#L100-L106), [`TimeRecognized`](../../Boundless/Problems/Curated/DB961.lean#L125-L128), [`polyBound`](../../Boundless/Problems/Curated/DB961.lean#L131-L132), and [`InP`](../../Boundless/Problems/Curated/DB961.lean#L135-L136) for standalone deterministic one-tape Turing machines over binary strings;
- [`GBST`](../../Boundless/Problems/Curated/DB961.lean#L218-L221), [`GBST.searchDepth`](../../Boundless/Problems/Curated/DB961.lean#L230-L236), [`GBST.IsValid`](../../Boundless/Problems/Curated/DB961.lean#L240-L241), and [`GBST.searchCost`](../../Boundless/Problems/Curated/DB961.lean#L248-L249) matching Sections 1–2 of `arXiv:1901.03783v4`;
- [`GBSTInstance`](../../Boundless/Problems/Curated/DB961.lean#L253-L257) and self-delimiting binary encoding [`encodeGBSTBin`](../../Boundless/Problems/Curated/DB961.lean#L260-L262) (built from [`encodeNatPF`](../../Boundless/Problems/Curated/DB961.lean#L147-L150) and [`encodeFinFun`](../../Boundless/Problems/Curated/DB961.lean#L191-L195)), proved injective in [`encodeGBSTBin_injective`](../../Boundless/Problems/Curated/DB961.lean#L264-L284);
- [`HasOptimalGBSTLe`](../../Boundless/Problems/Curated/DB961.lean#L288-L289), [`OptimalGBSTLang`](../../Boundless/Problems/Curated/DB961.lean#L292-L293), and [`OptimalGBSTInP`](../../Boundless/Problems/Curated/DB961.lean#L300-L301) formalizing polynomial-time decidability (`InP OptimalGBSTLang`).
- Sanity theorems verify a concrete $n = 2$ witness with weights $[3, 5]$ ([`sampleTree2_valid`](../../Boundless/Problems/Curated/DB961.lean#L323-L332), [`sampleTree2_cost`](../../Boundless/Problems/Curated/DB961.lean#L334-L341), [`sampleInst2_budget11_yes`](../../Boundless/Problems/Curated/DB961.lean#L344-L345), and [`sampleInst2_budget10_no`](../../Boundless/Problems/Curated/DB961.lean#L348-L444)).

## Sources

- Marek Chrobak, Mordecai Golin, J. Ian Munro, and Neal E. Young, *On Huang and Wong's algorithm for generalized binary split trees*, *Acta Informatica* 59(6):687–708 (2022), [arXiv:1901.03783](https://arxiv.org/abs/1901.03783) (Abstract and Sections 1–2).
- Marek Chrobak and Neal E. Young, *Classification via Two-Way Comparisons*, WADS 2023 / *ACM Transactions on Algorithms* (2025), [arXiv:2302.09692](https://arxiv.org/abs/2302.09692) (Section 1).
