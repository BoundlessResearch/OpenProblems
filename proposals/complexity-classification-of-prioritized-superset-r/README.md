# Complexity Classification of Prioritized Superset Repairs on Data-Graphs under Reg-GXPath Constraints

## Question

What is the computational complexity of the **prioritized superset repair** problems—covering repair existence, repair checking, repair computation, and consistent query answering (CQA)—for data-graphs constrained by $\mathrm{Reg\text{-}GXPath}$ expressions and its positive/node fragments ($\mathrm{PosReg\text{-}GXPath}$, $\mathrm{PosReg\text{-}GXPath}^{\mathrm{node}}$) across standard prioritization preorders (set inclusion, cardinality, prioritized set inclusion, prioritized cardinality, weights, and multiset orderings), in both data and combined complexity?

Formally, given a data-graph $G = (V, L_e, D)$ over edge labels $\Sigma_e$ and data values $\Sigma_n$, a set $R$ of $\mathrm{Reg\text{-}GXPath}$ integrity constraints (interpreting path constraints as requiring all pairs connected in $G'$, and node constraints as requiring all nodes in $G'$ to satisfy them), and a preference preorder $\preccurlyeq$, a $\preccurlyeq$-preferred superset repair is a minimal consistent super-graph $H \supseteq G$ that is optimal under $\preccurlyeq$. Can the full complexity classification obtained for prioritized subset repairs be established for prioritized superset repairs?

## Known

- Pardal, Cifuentes, Pin, Martinez, and Abriola (*Computational Complexity of Preferred Subset Repairs on Data-Graphs*, KR 2024 / arXiv:2402.09265v2, Section 7) provide a comprehensive complexity classification (Tables 1 and 2) for prioritized **subset** repairs and CQA across $\mathrm{PTime}$, $\mathrm{NP}$-complete, $\mathrm{coNP}$-complete, $\Delta_2^p$, and $\Pi_2^p$-complete regimes.
- For **superset** repairs, they explicitly leave the systematic study open (*"The same systematic study remains open for the complexity of the prioritized superset repair problem with constraints expressed in Reg-GXPath; it does not seem straightforward to extend the proofs and techniques used for subset repairs in the case of path expressions or node expressions (under unfixed constraints)."*), and conjecture that reasoning and CQA over superset repairs will be harder than for subset repairs.
- Prior works treat only non-preferred subset/superset repairs (`arXiv:2206.07504`, JAIR 2023, showing $\mathrm{EXPTIME}$-hardness / undecidability for certain superset cases) and weight- or multiset-preferred repairs (`arXiv:2304.00931`, AMW 2023, where precise complexity classes for superset repairs and Staworko-style prioritized criteria were left open). A 2026 preprint by Pin, Abriola, Cifuentes, Martínez, and Pardal (*Exploring the Boundaries of Tractable Consistent Answers in Data-Graphs*) studies CQA rather than resolving prioritized superset repairs.

## Sources

- **Primary source:** Nina Pardal, Santiago Cifuentes, Edwin Pin, Maria Vanina Martinez, and Sergio Abriola, *Computational Complexity of Preferred Subset Repairs on Data-Graphs*, KR 2024 / arXiv:2402.09265v2, Section 7 ([arXiv:2402.09265](https://arxiv.org/abs/2402.09265)).
- **Related context:** Sergio Abriola, Santiago Cifuentes, Nina Pardal, and Edwin Pin, *Data-graph repairs: the preferred approach*, AMW 2023 ([arXiv:2304.00931](https://arxiv.org/abs/2304.00931)); Sergio Abriola, Santiago Cifuentes, María Vanina Martínez, Nina Pardal, and Edwin Pin, *On the complexity of finding set repairs for data-graphs*, JAIR 76 (2023) ([arXiv:2206.07504](https://arxiv.org/abs/2206.07504)).
