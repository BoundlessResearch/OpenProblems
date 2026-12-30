# Existence of a Terminating Yet Unbounded Single-Path Linear-Constraint (SLC) Loop

## Question

A **single-path linear-constraint (SLC) loop** over $d \ge 1$ variables $x = (x_1, \dots, x_d) \in D^d$ (with numerical domain $D \in \{\mathbb{Z}, \mathbb{Q}, \mathbb{R}\}$) is specified by a finite system of rational (equivalently, integer after clearing denominators) linear inequalities
$$A x + B x' \le c,$$
defining the one-step transition relation $(x, x') \in D^d \times D^d$. Such a loop is **(universally) terminating** if it admits no infinite execution sequence $x^{(0)}, x^{(1)}, x^{(2)}, \dots$ in $D^d$, and **unbounded** if there exists an initial state $x^{(0)} \in D^d$ admitting valid finite executions of length $k$ for every $k \in \mathbb{N}$.

Open Problem 16 of Ben-Amram, Genaim, Ouaknine, and Worrell (`arXiv:2509.06752v3`, Section 6.5): Does there exist a terminating, yet unbounded, SLC loop (over $\mathbb{Z}$, $\mathbb{Q}$, or $\mathbb{R}$)?

## Known

- **Deterministic case**: As noted in Section 6.5 of Ben-Amram et al. (`arXiv:2509.06752v3`), a deterministic linear loop is bounded (every initial state has a finite maximum run length) if and only if it is terminating; non-determinism is therefore essential for any potential terminating yet unbounded SLC loop.
- **Related termination decidability results**: For 2-variable SLC loops, termination is decidable (Guilmant et al., 2024), and for octagonal SLC loops ($x_i \pm x_j \le c$, $\pm x_i \le c$), termination over $\mathbb{Z}$ and $\mathbb{R}$ is decidable in polynomial time (Bozga, Iosif, and Konečný, 2014). Over $\mathbb{Z}$, termination from a given polyhedral set of initial states is Ackermann-hard (Ben-Amram, 2014).
- **2026 decidability breakthrough over $\mathbb{R}$**: Karimov, Ouaknine, and Worrell (`arXiv:2612.11770v1`, December 2026) proved that universal termination of linear constraint loops $A x + B x' \ge c$ over $\mathbb{R}$ is decidable in arbitrary dimension $d$ by showing every non-terminating real loop admits a regular (exponential-polynomial) run and a bounded conic witness; however, their paper leaves the decidability of $\mathbb{Q}$ and $\mathbb{Z}$ open and does not resolve whether a terminating yet unbounded SLC loop exists.
- **Status through December 2026**: Open.

In the primary source ([arXiv:2509.06752](https://arxiv.org/abs/2509.06752)), the authors state verbatim: "This subarea of program analysis is challenging due to the existence of undecidable problems, and this Survey systematically explores approaches that mitigate this inherent difficulty."

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell, *Termination Analysis of Linear-Constraint Programs*, Foundations and Trends in Programming Languages **10**(1–2):1–145 (2026) / [`arXiv:2509.06752v3`](https://arxiv.org/abs/2509.06752) (July 2026; Section 6.5, Open Problem 16).
- Toghrul Karimov, Joël Ouaknine, and James Worrell, *Termination is Decidable for Linear Constraint Loops over the Reals*, [`arXiv:2612.11770v1`](https://arxiv.org/abs/2612.11770) (December 2026).
