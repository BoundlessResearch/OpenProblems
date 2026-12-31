# Polytime Reducibility of Expanding-Domain to Constant-Domain C-Validity in Q1=MLc

## Question

Consider the one-variable monodic first-order modal logic $\mathsf{Q}^1\mathsf{ML}_{=}^c$ with $n_{\mathrm{mod}} \ge 1$ modalities, nullary and unary predicates, equality, and partial non-rigid constants (where atomic formulas and equalities involving a non-designating constant at a world evaluate to false). Given a class $\mathcal{C}$ of multi-modal Kripke frames, a formula $\varphi$ is **expanding-domain $\mathcal{C}$-valid** if it holds at every world and domain element of every expanding-domain Kripke model over a frame in $\mathcal{C}$, and **constant-domain $\mathcal{C}$-valid** if it holds in every constant-domain Kripke model over a frame in $\mathcal{C}$.

Open problem of Artale, Hampson, Kontchakov, Mazzullo, and Wolter (`arXiv:2509.08165v2`, Section 8): Does there exist, for every number of modalities and every frame class $\mathcal{C}$, a polynomial-time reduction from expanding-domain $\mathcal{C}$-validity to constant-domain $\mathcal{C}$-validity (analogous to Theorem 27 for global $\mathcal{C}$-consequence)?

## Known

From the source abstract (arXiv:2509.08165):

> "While modal extensions of decidable fragments of first-order logic are usually undecidable, their monodic counterparts, in which formulas in the scope of modal operators have at most one free variable, are typically decidable."


- **Global consequence**: Artale et al. (`arXiv:2509.08165v2`, Theorem 27) proved via standard relativisation that for every frame class $\mathcal{C}$, global $\mathcal{C}$-consequence in expanding domains reduces in polynomial time to global $\mathcal{C}$-consequence in constant domains across $\mathsf{Q}^1\mathsf{ML}_{=}^c$ and richer monodic fragments, even with equality, non-rigid constants, and counting quantifiers.
- **Known failures of standard constructions for local $\mathcal{C}$-validity**: As noted immediately following the open problem in Section 8 (`4.3_expanding.tex`), the previously published relativisation claim in Gabbay et al. (2003, Proposition 3.20 (ii)) for equality-free $\mathcal{C}$-validity is incorrect, and standard relativisation fails for $\mathcal{C}$-validity in languages with equality over confluent intransitive frames.
- **Positive special cases**: Artale et al. (Theorem 28) establish a polynomial-time reduction for $\mathbf{K}_n$-validity (using the tree-model property on $\mathbf{K}_n$ frames), and also analyze transitive-closure fragments $\mathbf{K}_{*n}$ and $\mathbf{K}\mathbf{f}_n$ where expanding-domain reasoning is decidable (non-primitive recursive) while constant-domain reasoning is undecidable.
- **2026 related work**: Kontchakov, Shkatov, and Wolter (`arXiv:2603.04512v3`, June 2026) investigate independent fusions of one-variable first-order modal logics under expanding and constant domains (showing preservation fails once equality and non-rigid constants are present), leaving the general expanding-to-constant $\mathcal{C}$-validity reduction problem open through December 2026.

## Sources

- Alessandro Artale, Christopher Hampson, Roman Kontchakov, Andrea Mazzullo, and Frank Wolter, *Decidability in First-Order Modal Logic with Non-Rigid Constants and Definite Descriptions*, [`arXiv:2509.08165v2`](https://arxiv.org/abs/2509.08165) (October 2026; Section 8, discussion after Theorem 27).
- Roman Kontchakov, Dmitry Shkatov, and Frank Wolter, *Fusions of One-Variable First-Order Modal Logics*, [`arXiv:2603.04512v3`](https://arxiv.org/abs/2603.04512) (June 2026).
