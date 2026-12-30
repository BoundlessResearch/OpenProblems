# Completeness of the Ben-Amram et al. (2019) Algorithm for Monotone Polyhedral Recurrent Sets

## Question

Does the iterative backward-projection algorithm of Ben-Amram, Doménech, and Genaim (2019) always find a monotone polyhedral recurrent set of transitions for a rational single-path linear-constraint (SLC) loop $Q \subseteq \mathbb{Q}^{2n}$, whenever such a monotone polyhedral recurrent set of transitions exists?

Specifically, starting from $T_0 = Q$, the algorithm iterates $T_{i+1} = F(T_i)$ by adjoining monotonicity constraints $\mathbf{a} \cdot \mathbf{x} \le \mathbf{a} \cdot \mathbf{x}'$ for all generators $(\mathbf{a}, b)$ of the half-space polar $(\operatorname{proj}_{\mathbf{x}}(T_i))^\#$. Open Problem 13 asks whether this procedure always reaches a nonempty fixed point $T_k = T_{k+1}$ whenever $Q$ admits at least one monotone polyhedral recurrent set of transitions $G \subseteq Q$.

## Known

- A polyhedral set $G \subseteq \mathbb{Q}^{2n}$ is a recurrent set of transitions for $Q$ if $G \subseteq Q$ and $\operatorname{proj}_{\mathbf{x}'}(G) \subseteq \operatorname{proj}_{\mathbf{x}}(G)$; it is *monotone* if every affine half-space $(\mathbf{a}, b) \in (\operatorname{proj}_{\mathbf{x}}(G))^\#$ satisfies $\mathbf{a}\cdot\mathbf{x} \le \mathbf{a}\cdot\mathbf{x}'$ on $G$.
- Ben-Amram et al. (2019) introduced this operator while synthesizing multiphase-linear ranking functions (M$\Phi$RFs): when M$\Phi$RF synthesis fails, a nonempty fixed point of $F$ certifies non-termination.
- Non-termination w.r.t. an initial set $S_0$ can then be checked via $\operatorname{proj}_{\mathbf{x}}(G) \cap S_0 \neq \emptyset$.
- It remains open both whether every non-terminating rational SLC loop possesses a monotone polyhedral recurrent set (Open Problem 12) and whether the 2019 iterative algorithm is complete with respect to loops that do possess one (Open Problem 13).

In the primary source ([arXiv:2509.06752](https://arxiv.org/abs/2509.06752)), the authors state verbatim: "This subarea of program analysis is challenging due to the existence of undecidable problems, and this Survey systematically explores approaches that mitigate this inherent difficulty."

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2025), *Termination Analysis of Linear-Constraint Programs* ([arXiv:2509.06752v3](https://arxiv.org/abs/2509.06752)), Section 6.2, Open Problem 13.
