# Does intuitionistic modal logic with the master modality ($\mathsf{IM}$) have Craig interpolation?

## Question

Formulas of $\mathsf{IM}$ are built from propositional variables, $\bot$, $\wedge$, $\vee$, $\to$, a box modality $\Box$ and a master modality $\square^{\ast}$ interpreted over intuitionistic Kripke models (a preorder $(W,\le)$ with a modal relation $R$ compatible with $\le$ and a persistent valuation); $\square^{\ast}\varphi$ is forced at a world when $\varphi$ holds at every world reachable in $0$ or more $R$-steps, i.e. $\square^{\ast}$ is the reflexive–transitive closure of $R$. Validity means forcing at every world of every such model. Craig interpolation asks, for all $\varphi,\psi$, that whenever $\varphi\to\psi$ is $\mathsf{IM}$-valid there is an interpolant $\theta$ whose propositional variables lie in those common to $\varphi$ and $\psi$ with $\varphi\to\theta$ and $\theta\to\psi$ both $\mathsf{IM}$-valid. Does $\mathsf{IM}$ have Craig interpolation?

## Known

Zenger, "Intuitionistic Dynamic Logic" (arXiv:2607.13528, 15 Jul 2026), studies intuitionistic modal logic with the master modality $\mathsf{IM}$ and poses as Question 2: "Does $\mathsf{IM}$ have Craig/uniform/Lyndon interpolation?" The master modality is the reflexive–transitive closure of the modal accessibility relation, the intuitionistic analogue of a common-knowledge / "henceforth" operator. The question is genuinely in doubt because Studer and coauthors showed that classical common-knowledge logics (whose common-knowledge modality is the analogous reflexive–transitive closure) fail interpolation, so the fixpoint modality is a known obstruction. This record formalises the Craig variant only; the uniform and Lyndon variants of Question 2 are related but distinct. The nearest site entries concern different logics: CS-F-LOG-0088 (EXPSPACE-hardness of Fischer–Servi $\mathsf{FIK}$) and CS-F-LOG-0068 (uniform interpolation for propositional lax logic $\mathsf{PLL}$); neither treats the master modality. arXiv (ti: and all: searches) and web searches in December 2026, and the October 2026 AI bulk releases, show no resolution.

## Sources

- [Intuitionistic Dynamic Logic](https://arxiv.org/abs/2607.13528)
