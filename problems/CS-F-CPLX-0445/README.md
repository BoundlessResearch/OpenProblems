# Membership in W[2] of Parameterized Subset Sum for All Nilpotent Permutation Groups

## Question

For a class of groups $\mathsf{C}$, the **parameterized subset sum problem** $\mathsf{pSSS}[\mathsf{C}]$ takes as input a finite description of a group $G \in \mathsf{C}$, elements $h, g_1, \dots, g_m \in G$, and parameter $k \in [1, m]$, and asks whether there exist $\epsilon_1, \dots, \epsilon_m \in \{0, 1\}$ with $\sum_{i=1}^m \epsilon_i = k$ such that
$$h = g_1^{\epsilon_1} g_2^{\epsilon_2} \cdots g_m^{\epsilon_m}.$$

Let $\mathsf{NilPG}$ denote the class of all finite nilpotent permutation groups $G = \langle g_1, \dots, g_m \rangle \le \operatorname{Sym}(n)$, where permutations are given in one-line notation on $[1, n]$. Equivalently, $G$ is nilpotent if its lower central series $\gamma_{d+1}(G)$ reaches $\{1\}$ for some (unbounded) nilpotency class $d$.

**Open Problem (`arXiv:2611.27244v1`, Section 6, p. 36):** Does $\mathsf{pSSS}[\mathsf{NilPG}]$—parameterized subset sum for the class of *all* nilpotent permutation groups without a fixed bound on the nilpotency class—belong to $\mathrm{W}[2]$?

## Known

From the source abstract (arXiv:2611.27244):

> "We show that parameterized subset sum for binary-encoded integers belongs to $\mathsf{W}[2]$, where the parameter is the number of selected integers."


- Lohrey (`arXiv:2611.27244v1`, Theorem 4.4) improved the classical $\mathrm{W}[3]$ upper bound of Buss and Islam (2007) for parameterized subset sum over the integers ($\mathsf{pSSS}[\mathbb{Z}]$, with binary-encoded integers) to **$\mathrm{W}[2]$**.
- For every fixed nilpotency class $d \ge 1$, letting $\mathsf{Nil}_d\mathsf{PG}$ be the class of $d$-step nilpotent permutation groups, Lohrey (`arXiv:2611.27244v1`, Theorem 6.6) proved that $\mathsf{pSSS}[\mathsf{Nil}_d\mathsf{PG}] \in \mathrm{W}[2]$ (via reduction to weighted CNF satisfiability using polynomial coordinate representations of free nilpotent groups and reduction to abelian permutation groups), and likewise for the order-restricted and repetition-allowing variants $\mathsf{pSSS}_{\le}$, $\mathsf{pF}$, and $\mathsf{pF}_{\le}$.
- For solvable permutation groups of fixed derived length $d \ge 1$, $\mathsf{pSSS}[\mathsf{Sol}_d\mathsf{PG}] \in \mathrm{W}[2d]$ (`arXiv:2611.27244v1`, Theorem 5.6).
- Without a fixed bound on the nilpotency class, Lohrey (`arXiv:2611.27244v1`, Section 7, Theorem 7.5) proved that $\mathsf{pF}_{\le}[\mathsf{NilPG}]$, $\mathsf{pF}[\mathsf{NilPG}]$, $\mathsf{pSSS}_{\le}[\mathsf{NilPG}]$, and $\mathsf{pSSS}[\mathsf{NilPG}]$ are all **$\mathrm{W}[2]$-hard** already for permutation $2$-groups, leaving $\mathrm{W}[2]$-membership (and hence exact $\mathrm{W}[2]$-completeness) open.

## Sources

- Markus Lohrey, "Parameterized Subset Sum for Integers and Solvable Permutation Groups", [arXiv:2611.27244v1](https://arxiv.org/abs/2611.27244), Nov 20, 2026, Sections 2, 3, 6, and 7.
