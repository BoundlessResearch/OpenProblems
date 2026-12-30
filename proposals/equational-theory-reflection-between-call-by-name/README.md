# Equational Theory Reflection Between Call-by-Name and the dBang-Calculus (Converse of Theorem 27.1)

## Question

Does the embedding of the distant call-by-name $\lambda$-calculus ($\mathsf{dCBN}$) into the distant Bang-calculus ($\mathsf{dBang}$, $\Lambda_!$) reflect equality in the smallest consistent equational theory equating meaningless terms ($\mathcal{H}_{\mathsf{dCBN}}$ versus $\mathcal{H}_{\mathsf{dBang}}$)?

Specifically, Kesner, Arrial, and Guerrieri (*FSCD 2024*, `LIPIcs.FSCD.2024.1`, Section 5.3, Theorem 27.1, p. 16) prove the forward direction $t \equiv_{\mathcal{H}_{\mathsf{dCBN}}} u \implies \dots$ (preserving $\mathcal{H}_{\mathsf{dCBN}}$-equivalence under translation into $\mathcal{H}_{\mathsf{dBang}}$) and state:

> "We strongly conjecture that the converse of Theorem 27.1 also holds."

## Known

- **Operational & logical characterization of meaningfulness**: Kesner, Arrial, and Guerrieri (`LIPIcs.FSCD.2024.1` / `arXiv:2404.06361v1`) characterize meaningful terms in $\mathsf{dBang}$ via typability and inhabitation in a non-idempotent intersection type system (System $\mathsf{B}$), prove consistency of the smallest equational theory $\mathcal{H}$ equating all meaningless terms, prove genericity for surface and full contexts, and show $\mathcal{H}$ admits a unique consistent maximal extension $\mathcal{H}^*$ coinciding with observational equivalence.
- **Subsumption of $\mathsf{dCBN}$ and $\mathsf{dCBV}$**: In the extended preprint (`arXiv:2404.06361v1`, Section 6), relating $\mathcal{H}$ and $\mathcal{H}^*$ in $\mathsf{dBang}$ to the corresponding theories in $\mathsf{dCBN}$ and $\mathsf{dCBV}$ was highlighted as future work; the camera-ready proceedings (`LIPIcs.FSCD.2024.1`, Section 5.3, Theorem 27) established the forward preservation direction for $\mathcal{H}_{\mathsf{dCBN}}$ into $\mathcal{H}_{\mathsf{dBang}}$, while leaving the converse reflection direction open as a conjecture. (Note: `arXiv:2404.06361v1` numbers `dCBV Qualitative Surface Genericity` as Theorem 27, whereas `LIPIcs.FSCD.2024.1` Theorem 27.1 states the $\mathcal{H}_{\mathsf{dCBN}}$/$\mathcal{H}_{\mathsf{dBang}}$ equational-theory relationship.)
- **Recent progress (2025–2026)**: Quantitative metrics and approximation theories for the distant Bang-calculus have been studied by Maestracci and Pistone (`LIPIcs.CSL.2025.34`) and by Chardonnet, Chouquet, and Kerinec (`arXiv:2601.05199v4`, June 2026), without settling the converse of `LIPIcs.FSCD.2024.1` Theorem 27.1.

In the primary source ([arXiv:2404.06361](https://arxiv.org/abs/2404.06361)), the authors state verbatim: "This paper studies the notion of meaningfulness for a unifying framework called dBang-calculus, which subsumes both call-by-name (dCbN) and call-by-value (dCbV)."

## Sources

- Delia Kesner, Victor Arrial, and Giulio Guerrieri, *"Meaningfulness and Genericity in a Subsuming Framework"*, 9th International Conference on Formal Structures for Computation and Deduction (FSCD 2024), LIPIcs Vol. 299, Article 1, pp. 1:1–1:23, Section 5.3 (Theorem 27, p. 16). [DOI:10.4230/LIPIcs.FSCD.2024.1](https://doi.org/10.4230/LIPIcs.FSCD.2024.1)
- Full preprint: [arXiv:2404.06361v1](https://arxiv.org/abs/2404.06361) (Section 6, Conclusion)
- Related 2026 work: Alexis Chardonnet, Jules Chouquet, and Étienne Kerinec, *"Approximation theory for distant Bang calculus"*, [arXiv:2601.05199v4](https://arxiv.org/abs/2601.05199) (2026)
