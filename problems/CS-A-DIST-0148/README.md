# Exact Multi-Round Color-Reduction Thresholds in the Anonymous LOCAL Model Beyond Two Rounds

## Question

Consider deterministic color reduction in the anonymous LOCAL model (without unique node identifiers) on graphs of maximum degree $\Delta \ge 4$, starting from a proper $c_{\mathrm{in}}$-coloring. Kashyap, Huszar, Kerber, and Maus (arXiv:2612.21141v1) prove that two communication rounds do not suffice to reduce a proper $(2\Delta + 1)$-coloring to a proper $(\Delta + 1)$-coloring for any $\Delta \ge 4$, while giving a general two-round upper bound reducing $2\Delta + 1$ colors to $2\Delta - 2$ colors for all $\Delta \ge 3$. Close the gap between these bounds and extend the theory beyond two rounds by determining: (1) for every $\Delta \ge 4$, the exact minimum output palette size $c_2^*(\Delta) \in [\Delta + 2, 2\Delta - 2]$ achievable in two rounds from a $(2\Delta + 1)$-coloring in the anonymous LOCAL model; and (2) for any fixed constant $r \ge 3$, the sharp round-elimination threshold $f_r(\Delta)$ characterizing the largest input palette $c_{\mathrm{in}}$ reducible to a proper $(\Delta + 1)$-coloring in exactly $r$ rounds.

## Known

Local symmetry breaking without unique identifiers governs fundamental round-complexity limits in distributed graph algorithms and parallel scheduling. Kashyap et al. (arXiv:2612.21141v1, Dec 2026) establish the first genuinely two-round LOCAL color-reduction lower bound via neighborhood-graph round elimination, leaving the exact two-round palette optimum $c_2^*(\Delta)$ and $r \ge 3$ round thresholds open.

## Sources

- [Distributed Color Reduction Beyond Iterated One-Round Algorithms (arXiv:2612.21141)](https://arxiv.org/abs/2612.21141)
