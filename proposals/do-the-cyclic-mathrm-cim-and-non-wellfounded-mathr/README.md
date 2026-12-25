# Do the cyclic ($\mathrm{cIM}$) and non-wellfounded ($\mathrm{nIM}$) proof systems for intuitionistic master-modality logic admit cut elimination?

## Question

Let $\mathsf{IM}$ be intuitionistic propositional logic extended with a box modality and a master modality (the reflexive–transitive closure of the modal accessibility relation). For its proof theory one considers $\mathrm{nIM}$, a non-wellfounded sequent calculus whose derivations are (possibly) infinite derivation trees subject to a global trace/progress (soundness) condition on infinite branches, and $\mathrm{cIM}$, the cyclic calculus whose derivations are the regular (finitely presentable) non-wellfounded derivations given by finite trees with back-edges satisfying the same global condition. Each system includes a cut rule. The question asks whether $\mathrm{cIM}$ and $\mathrm{nIM}$ admit cut elimination, i.e. whether every sequent derivable using cut is derivable by a cut-free derivation of the same system.

## Known

Zenger, "Intuitionistic Dynamic Logic" (arXiv:2607.13528, 15 Jul 2026), develops the non-wellfounded calculus $\mathrm{nIM}$ (used to establish completeness) and the cyclic calculus $\mathrm{cIM}$ (obtained by translating non-wellfounded proofs into regular cyclic ones) for intuitionistic modal logic with the master modality, and poses as Question 3: "Do $\mathrm{cIM}$ and $\mathrm{nIM}$ admit cut elimination?" Completeness of $\mathrm{cIM}$ is established in the source, but cut elimination for these cyclic / non-wellfounded systems is left open (only a partial result is given). Sierra-Miranda and Studer, "Cut elimination for a non-wellfounded system for the master modality" (arXiv:2505.02700, May 2025), prove cut elimination only for the classical logic $\mathsf{K}^{+}$, not the intuitionistic cyclic/non-wellfounded systems here. Note cut elimination for a FINITARY inductive calculus with an explicit master-induction rule is a different (and likely more tractable) question than the one posed, which concerns the cyclic/non-wellfounded systems. The nearest site entry CS-F-LOG-0092 (cut-free completeness of Kozen's axiomatisation of the modal $\mu$-calculus) concerns a different logic. arXiv (ti: and all: searches) and web searches in December 2026, and the October 2026 AI bulk releases, show no resolution.

## Sources

- [Intuitionistic Dynamic Logic](https://arxiv.org/abs/2607.13528)
- [Cut elimination for a non-wellfounded system for the master modality](https://arxiv.org/abs/2505.02700)
