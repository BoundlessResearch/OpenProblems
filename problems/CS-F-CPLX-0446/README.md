# Exact Complexity (Pi_2^P Membership) of Universality and Inclusion for Deterministic Limit Parikh Automata

## Question

A **deterministic limit Parikh automaton** (deterministic limit PA) over $\omega$-words is a tuple $\mathcal{A} = (Q, \Sigma, q_0, \Delta, F, C)$ of dimension $d \ge 1$, where $(Q, \Sigma, q_0, \Delta, F)$ is a complete deterministic finite automaton with $\mathbb{N}^d$-labeled transitions $\Delta : Q \times \Sigma \to \mathbb{N}^d \times Q$ and $C \subseteq \mathbb{N}_\infty^d$ is an explicitly binary-encoded semi-linear set over $\mathbb{N}_\infty = \mathbb{N} \cup \{\infty\}$. An infinite word $\alpha = \alpha_1 \alpha_2 \dots \in \Sigma^\omega$ is accepted along its unique infinite run $r = r_1 r_2 \dots$ with $r_i = (p_{i-1}, \alpha_i, \mathbf{v}_i, p_i)$ if:
1. $p_i \in F$ for infinitely many $i \ge 1$; and
2. the limit Parikh vector $\rho(r) \in \mathbb{N}_\infty^d$ belongs to $C$, where the $j$-th component of $\rho(r)$ is $\infty$ if $(\mathbf{v}_i)_j > 0$ for infinitely many $i$, and the finite sum $\sum_{i \ge 1} (\mathbf{v}_i)_j \in \mathbb{N}$ otherwise.

For deterministic limit PA, Grobler and Siebertz proved that universality ($L_\omega(\mathcal{A}) = \Sigma^\omega$), universal safety model checking, and language inclusion ($L_\omega(\mathcal{A}_1) \subseteq L_\omega(\mathcal{A}_2)$, i.e., universal PA model checking) are all decidable and $\Pi_2^{\mathrm{P}}$-hard, leaving an exponential/elementary gap in the upper bound.

**Open Problem (`arXiv:2401.14737v1`, Section 1 & Section 5 Conjecture 1):** Are universality, universal safety model checking, and inclusion for deterministic limit Parikh automata solvable in $\Pi_2^{\mathrm{P}}$ (and hence $\Pi_2^{\mathrm{P}}$-complete under binary counter and semi-linear encodings)?

## Known

From the source abstract (arXiv:2401.14737):

> "Various variants of Parikh automata on infinite words have recently been introduced in the literature."


- Among all variants of Parikh automata on infinite words studied by Grobler and Siebertz (`arXiv:2401.14737v1`), deterministic limit PA are the **only** deterministic Parikh model generalizing the $\omega$-regular languages, the only one effectively closed under all Boolean operations, and the only one whose common decision and model checking problems are all decidable.
- Specifically, Grobler and Siebertz prove that for deterministic limit PA: emptiness and existential safety/PA model checking (intersection emptiness) are $\mathrm{coNP}$-complete, membership of ultimately periodic words is $\mathrm{NP}$-complete (`arXiv:2401.14737v1`, Section 5), and universality and inclusion are decidable (via effective complementation, intersection, and emptiness) and **$\Pi_2^{\mathrm{P}}$-hard** (`arXiv:2401.14737v1`, Section 5).
- Under the promise that the target semi-linear set $C$ (or $C_2$) can be complemented in polynomial time, universality and inclusion for both deterministic limit PA and deterministic strong reset PA drop to $\mathrm{coNP}$-complete (`arXiv:2401.14737v1`, Section 5). For deterministic strong reset PA without that promise, universality and inclusion are settled as $\Pi_2^{\mathrm{P}}$-complete (`arXiv:2401.14737v1`, Section 5).

## Sources

- Mario Grobler and Sebastian Siebertz, "Deterministic Parikh Automata on Infinite Words", [arXiv:2401.14737v1](https://arxiv.org/abs/2401.14737), Jan 26, 2024 (rev. v2 May 24, 2024), Sections 1, 2, 3, and 5.
