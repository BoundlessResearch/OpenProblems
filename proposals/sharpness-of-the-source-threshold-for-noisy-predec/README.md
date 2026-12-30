# Sharpness of the Source Threshold for Noisy Predecessor Search under Prefix-Bounded Correlated Errors

## Question

Consider noisy predecessor search on $n$ ordered keys where comparison outcomes are driven by an arbitrary correlated source $\nu$ on an infinite tape $\mathcal{A}^{\mathbb{N}}$ satisfying the cumulative prefix-bounded randomness condition $\nu[w] \le D \cdot P[w]^s$ for every finite prefix $w \in \mathcal{A}^*$ (with reference product law $P = \pi^{\mathbb{N}}$, exponent $s \in (0, 1]$, and budget $D \ge 1$). In Xu (2026), verified backtracking attains any prescribed error probability $\eta \in (0, 1)$ whenever $s \ge s_c$, where the threshold $s_c \in (0, 1)$ is implicitly defined by $2\sqrt{a_{s_c} b_{s_c}} = 1$, with expected query complexity $O(\log^3(n/\eta))$ at $s = s_c$ (for fixed $D$) and $O(\log(n/\eta)/(s - s_c))$ at a fixed margin $s > s_c$.

Is the threshold $s_c$ sharp for noisy predecessor search—that is, below $s_c$, can an admissible source $\nu \in \mathcal{Q}_{s,D}$ defeat every comparison-based search strategy, or can some search algorithm (or tighter analysis of excursions beyond the starting distance) tolerate source exponents strictly below $s_c$?

## Known

- Under independent noise ($s = 1, D = 1$), noisy binary search / predecessor search solves the problem with error $\eta$ using $O(\log(n/\eta))$ queries (Feige et al., 1994; Karp and Kleinberg, 2007).
- Xu (2026, Section 5) establishes a prefix-cover upper bound via verified backtracking that guarantees error at most $\eta$ for all $s \ge s_c$, exhibiting the cubic-to-linear transition in $\log(n/\eta)$ between $s = s_c$ and $s > s_c$.
- Unlike local $k$-CNF SAT search (Section 4 of Xu, 2026), where the source threshold $s_*$ is proved sharp via a matching lower bound, Section 5 notes that an excursion beyond the starting distance must pass through verified nodes, so no instance realizes the adverse weight $b_s$ along an entire long excursion and the true sharp threshold for noisy predecessor search may lie strictly below $s_c$.

In the primary source ([arXiv:2607.17469](https://arxiv.org/abs/2607.17469)), the authors state verbatim: "For noisy predecessor search with prefix-bounded comparison errors, verified backtracking attains any prescribed error probability at or above a source threshold whose sharpness we leave open, with the same cubic-to-linear query bounds."

## Sources

- Yunbei Xu (2026), *Local Search with Correlated Randomness* ([arXiv:2607.17469v4](https://arxiv.org/abs/2607.17469)), Abstract, Section 5, and Section 7.
