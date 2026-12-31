# Depth-3 threshold between deterministic and adversarial half-duplex communication complexity

## Question

Let $\mathrm{CC}(f)$ denote deterministic two-party communication complexity and $C_a(f)$ denote worst-case adversarial half-duplex communication complexity (where in each round each player independently chooses to `send` a bit or `recv`, and simultaneous receives yield arbitrary independent bits). Does $\mathrm{CC}(f) = C_a(f)$ hold for all total functions $f : X \times Y \to Z$ satisfying $C_a(f) \le 3$?

## Known

From the source abstract (arXiv:2612.08850):

> "Vereshchagin and Dektiarev (Sb. Math. 216:6 (2025), 742–779; arXiv:2405.16881) refuted the conjecture that adversarial half-duplex communication complexity $C_a^{\mathrm{hd}}(f)$ equals classical communication complexity $\mathrm{CC}(f)$ on all total functions ($5$ vs. $6$ on a $13$-valued function)..."


- Kuptsov (Dec 5, 2026) disproved the $C_a(f) \le \mathrm{CC}(f) \le \dots$ equality hypothesis at depth $4$ by constructing explicit total functions ($U_4$ with $5$ output values and a Boolean function $B$) satisfying $C_a = 4$ and $\mathrm{CC} = 5$, and lifted this to an asymptotic linear gap $\mathrm{CC}(F_n) \ge (1 + \delta) C_a(F_n)$.
- Follow-up work by Kuptsov (Dec 8, 2026, arXiv:2612.14026) analyzed half-duplex fooling sets for depth $2n + 2 \ge 4$ protocols, leaving the $C_a(f) \le 3$ boundary untouched.
- For $C_a(f) \le 2$, equality $\mathrm{CC}(f) = C_a(f)$ is straightforward; the depth-$3$ threshold remains open.

## Sources

- Timur Kuptsov, "A Linear Separation Between Classical and Adversarial Half-Duplex Communication Complexity for Total Boolean Predicates", [arXiv:2612.08850](https://arxiv.org/abs/2612.08850), Dec 2026, Section 6, Open Problem 2.
