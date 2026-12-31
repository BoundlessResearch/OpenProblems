# Improving Cubic Document-Adjustment Complexity for Chomsky Normal Form Extraction Grammars in Document Spanners

## Question

In the document spanners framework for information extraction, an **extraction grammar** $G = (X, V, \Sigma, P, S)$ is a context-free grammar whose terminal alphabet is extended by capture-variable operations $\Gamma_X = \{\vdash_x, \dashv_x \mid x \in X\}$; it generates *ref-words* over $(\Sigma \cup \Gamma_X)^*$. Let $\mathrm{clr} : (\Sigma \cup \Gamma_X)^* \to \Sigma^*$ be the projection that erases all variable operations, and for a document $d = \sigma_1 \cdots \sigma_n \in \Sigma^*$, let $\mathrm{Ref}(G, d) = \{r \in L(G) \mid \mathrm{clr}(r) = d\}$.

Given an extraction grammar $G$ in Chomsky Normal Form (CNF) and a document $d$ of length $|d| = n$, the **document-adjustment** step constructs an adjusted grammar $G_d$ whose language is exactly $L(G_d) = \mathrm{Ref}(G, d)$ (using CYK-style indexed non-terminals $A_{i,j}$ for $1 \le i \le j \le n$ and $A_\epsilon$, after eliminating useless non-terminals). Peterfreund (ICDT 2021, Proposition 21) proves that $G_d$ can be constructed in $O(|d|^3 |G|)$ time.

**Open Problem (Peterfreund, ICDT 2021, Section 4.1):** Can the $O(|d|^3 |G|)$ complexity of the document-adjustment step for CNF extraction grammars be improved—in particular, to strictly subcubic time in $|d|$?

## Known

From the source abstract (arXiv:2003.06880):

> "We propose a new grammar-based language for defining information-extractors from documents (text) that is built upon the well-studied framework of document spanners for extracting structured data from text."


- **CYK-style cubic adjustment (Proposition 21 of Peterfreund, ICDT 2021):** Because the adjusted grammar $G_d$ creates binary productions $A_{i,j} \to B_{i,i'} C_{i'+1,j}$ for all $1 \le i \le i' < j \le |d|$ and $A \to BC \in P$, the direct construction runs in $O(|d|^3 |G|)$ time. Peterfreund notes that Earley-style parsing ideas might reduce the complexity for structured or restricted inputs, while leaving the general improvement open.
- **Overall enumeration preprocessing (Peterfreund 2021/2023; Amarilli et al., PODS 2022):** Peterfreund used $G_d$ inside a quintic-preprocessing $O(|d|^5)$, constant-delay enumeration algorithm for unambiguous extraction grammars. Subsequent work by Amarilli, Jachiet, Muñoz, and Riveros (PODS 2022) improved the overall preprocessing time for unambiguous annotated/extraction grammars to cubic $O(|d|^3)$ with constant delay—matching, rather than breaking, the cubic barrier in $|d|$.
- **Relation to CFG parsing:** Standard context-free grammar recognition reduces to context-free spanner evaluation, so any purely combinatorial subcubic algorithm in $|d|$ faces the well-known Boolean Matrix Multiplication (BMM) barrier for combinatorial CFG parsing, whereas fast-matrix-multiplication techniques ($O(|d|^\omega)$) or compact representations of $G_d$ remain open in this setting.

## Sources

- Liat Peterfreund, *"Grammars for Document Spanners"*, 24th International Conference on Database Theory (ICDT 2021), LIPIcs Vol. 186, Article 7, pp. 7:1–7:18 (Section 4.1, Proposition 21). [https://drops.dagstuhl.de/storage/00lipics/lipics-vol186-icdt2021/LIPIcs.ICDT.2021.7/LIPIcs.ICDT.2021.7.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol186-icdt2021/LIPIcs.ICDT.2021.7/LIPIcs.ICDT.2021.7.pdf)
- Liat Peterfreund, *"Enumerating Grammar-Based Extractions"*, Discrete Applied Mathematics 341:372–392 (2023); `arXiv:2003.06880v6` [cs.DB], January 24, 2023. [https://arxiv.org/abs/2003.06880](https://arxiv.org/abs/2003.06880)
- Antoine Amarilli, Louis Jachiet, Martín Muñoz, and Cristian Riveros, *"Efficient Enumeration for Annotated Grammars"*, PODS 2022, pp. 291–300. [https://doi.org/10.1145/3517804.3524155](https://doi.org/10.1145/3517804.3524155)
