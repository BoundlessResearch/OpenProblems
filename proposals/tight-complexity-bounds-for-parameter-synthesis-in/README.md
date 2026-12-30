# Tight Complexity Bounds for Parameter Synthesis in One-Counter Automata

## Question

A **parametric one-counter automaton** (SOCAP) extends a finite-state automaton with one non-negative integer counter and finitely many non-negative integer parameters $X$ appearing in counter updates and zero/threshold tests. The **parameter synthesis problem** for an $\omega$-regular specification $\varphi$ asks whether there exists a valuation of the parameters $X$ such that *all* infinite runs of the resulting one-counter automaton satisfy $\varphi$.

Pérez and Raha establish new decidability and doubly/triply exponential upper bounds for SOCAP synthesis (and for the restricted fragment `OCAPT` where parameters appear only in counter tests) by encoding complement synthesis into a decidable $\forall\exists$ fragment of Presburger arithmetic with divisibility (`BIL`), after observing that Lechner's broader target fragment $\forall\exists_{\mathrm{R}}\mathrm{PAD}^+$ is undecidable. A large complexity gap remains between known hardness lower bounds and the best known upper bounds across all these problems:

- **Reachability synthesis (SOCAP):** $\mathrm{coNP}$-hard vs. $\mathrm{2NEXP}$ (and $\mathrm{BIL}$ validity: $\mathrm{coNP}$-hard vs. $\mathrm{co2NEXP}$).
- **Safety, Büchi, and co-Büchi synthesis (SOCAP):** $\mathrm{NP}^{\mathrm{NP}}$-hard vs. $\mathrm{2NEXP}$.
- **LTL synthesis (SOCAP):** $\mathrm{PSPACE}$-hard vs. $\mathrm{3NEXP}$ (and for `OCAPT`, $\mathrm{EXPSPACE}$ upper bound).

**Open Problem (`LIPIcs.CSL.2022.33`, Section 6, p. 33:16):** Are the upper bounds of Pérez and Raha tight, or can the gaps between the $\mathrm{coNP}$ / $\mathrm{NP}^{\mathrm{NP}}$ / $\mathrm{PSPACE}$ lower bounds and the $\mathrm{2NEXP}$ / $\mathrm{3NEXP}$ (and `co2NEXP` for `BIL`) upper bounds be closed?

## Known

- Pérez and Raha (`LIPIcs.CSL.2022.33` / `arXiv:2005.01071`, Theorem 4) prove that the `BIL` fragment of Presburger arithmetic with divisibility is decidable in $\mathrm{co2NEXP}$, yielding $\mathrm{2NEXP}$ upper bounds for Reachability, Safety, Büchi, and co-Büchi parameter synthesis in SOCAP (Theorem 10) and $\mathrm{3NEXP}$ for LTL parameter synthesis (Corollary 17).
- On the hardness side, Reachability synthesis for SOCAP (and `BIL` non-validity) is $\mathrm{coNP}$-hard via SubsetSum reduction (Proposition 23), while Safety/Büchi/co-Büchi are $\mathrm{NP}^{\mathrm{NP}}$-hard and LTL synthesis is $\mathrm{PSPACE}$-hard (`LIPIcs.CSL.2022.33`, Table 1).
- When parameters appear only in tests (`OCAPT`), LTL parameter synthesis is shown to lie in $\mathrm{EXPSPACE}$ (`LIPIcs.CSL.2022.33`, Corollary 19).
- Literature checks through December 2026 find no resolution closing these complexity gaps for SOCAP parameter synthesis or `BIL` validity.

In the primary source ([arXiv:2005.01071](https://arxiv.org/abs/2005.01071)), the authors state verbatim: "We study the (parameter) synthesis problem for one-counter automata with parameters."

## Sources

- Guillermo A. Pérez and Ritam Raha, "Revisiting Parameter Synthesis for One-Counter Automata", *30th EACSL Annual Conference on Computer Science Logic (CSL 2022)*, LIPIcs Vol. 216, Article 33, pp. 33:1–33:18, [DOI:10.4230/LIPIcs.CSL.2022.33](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CSL.2022.33) ([arXiv:2005.01071](https://arxiv.org/abs/2005.01071)), Table 1 and Sections 3–6.
