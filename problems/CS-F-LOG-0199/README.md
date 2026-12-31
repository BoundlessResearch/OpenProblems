# Combinatorial Characterisation of Full First-Order Bicategory Diagrams

## Question

First-order bicategories (Bonchi, Di Giorgio, Haydon, and Sobociński, `LICS 2024`; `LMCS 22(2), 2026` / `arXiv:2505.05306v6`) combine cartesian bicategories (capturing the $\exists\land$ "white" fragment via comonoids and special Frobenius bimonoids) with De Morgan dual linear bicategories (capturing the $\forall\lor$ "black" fragment) to yield a sound and complete equational string-diagrammatic algebra for full first-order logic over any monoidal signature $\Sigma$.

For the existential-conjunctive (white) fragment of the free first-order bicategory $\mathcal{F}_\Sigma$, arrows correspond combinatorially to finite interface hypergraphs so that logical entailment matches hypergraph morphisms, enabling double-pushout (DPO) graph rewriting for automated diagrammatic deduction. Does an analogous combinatorial characterisation exist for the *entire* free first-order bicategory $\mathcal{F}_\Sigma$ (with arbitrary nesting of white $\otimes, \mathbin{;\!\!_\circ}$ and black $\bullet\!\!\times, \mathbin{;\!\!_\bullet}$ fragments)?

**Open Problem (`LIPIcs.MFCS.2026.44`, Section 7 "Conclusions and Future work"):** *"Extending this perspective to the whole of $\mathcal{F}_\Sigma$ would require a combinatorial characterisation of its diagrams, which remains an open problem, although recent progress in this direction has been reported in [46]."*

## Known

- For the regular ($\exists\land$-only) fragment, Bonchi, Seeber, and Sobociński (`CSL 2018`, `LIPIcs.CSL.2018.13`) identified diagrams of free cartesian bicategories with finite interface cospans of hypergraphs (connecting directly to Chandra–Merlin conjunctive-query homomorphisms), supporting DPO string-diagram rewriting (`JACM 2022`).
- In `MFCS 2026` (`LIPIcs.MFCS.2026.44`), Bonchi, Di Giorgio, Di Virgilio, and Sobociński characterized elementary morphisms of models as monoidal lax natural transformations and proved diagrammatic versions of the Tarski–Vaught test, Skolemisation, and the downward Löwenheim–Skolem theorem, suggesting that model morphisms may guide the search for combinatorial structures capturing all of $\mathcal{F}_\Sigma$.
- A complete combinatorial (hypergraph-like) characterization capturing equality and entailment across arbitrarily nested white/black first-order bicategory diagrams remains open.

In the primary source ([arXiv:2505.05306](https://arxiv.org/abs/2505.05306)), the authors state verbatim: "This was until 1941, when Tarski raised the question on the existence of a complete axiomatisation for it."

## Sources

- Filippo Bonchi, Alessandro Di Giorgio, Roberto Di Virgilio, and Paweł Sobociński, "Functorial Semantics for First-Order Theories", *51st International Symposium on Mathematical Foundations of Computer Science (MFCS 2026)*, LIPIcs Vol. 386, pp. 44:1–44:18, [doi:10.4230/LIPIcs.MFCS.2026.44](https://doi.org/10.4230/LIPIcs.MFCS.2026.44), Sections 3 and 7.
- Filippo Bonchi, Alessandro Di Giorgio, Nathan Haydon, and Paweł Sobociński, "The Calculus of Neo-Peircean Relations", *Logical Methods in Computer Science*, Vol. 22(2):29, pp. 1–75, Jun 2026, [arXiv:2505.05306v6](https://arxiv.org/abs/2505.05306).
