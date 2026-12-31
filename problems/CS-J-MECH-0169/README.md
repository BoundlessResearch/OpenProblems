# Truthful 2-Approximation to Optimal Welfare in Single-Item Interdependent-Value Auctions with Submodular-Over-Signals Valuations Beyond Binary Signals

## Question

Consider a single-item auction with $n$ bidders and interdependent valuations $v_1(s), \dots, v_n(s) \ge 0$ that are monotone non-decreasing and satisfy Submodularity Over Signals (SOS) on finite signal spaces $s = (s_1, \dots, s_n) \in S_1 \times \dots \times S_n$ beyond binary signals ($|S_i| \ge 2$). Does there always exist a randomized ex-post incentive-compatible and individually rational (ex-post IC-IR in expectation) mechanism $M = (x, p)$ achieving a $2$-approximation to the optimal social welfare—that is, $\sum_{i=1}^n x_i(s) v_i(s) \ge \frac{1}{2} \max_i v_i(s)$ for every signal profile $s$?

## Known

From the source abstract (arXiv:2107.08806):

> "Interdependent values make basic auction design tasks -- in particular maximizing welfare truthfully in single-item auctions -- quite challenging."


- Eden et al. (STOC 2019 / `arXiv:1903.08384v2`) proved an unconditional lower bound of $2$ for randomized ex-post IC-IR welfare approximation even with $n = 3$ bidders and binary signals (the triangle example), and gave a truthful $4$-approximation for SOS valuations.
- In *Auctions with Interdependence and SOS: Improved Approximation* (`arXiv:2107.08806v1`, Section 2.1 & Appendix), Ameer Amer and Inbal Talgam-Cohen closed the binary-signal gap by proving existence of a randomized ex-post IC-IR (in expectation) $2$-approximation for binary signals, and asked in the Appendix (`main.tex` L1126–1127) whether this tight $2$-approximation extends beyond binary signals.
- Follow-up progress through December 2026 has narrowed the gap without resolving truthfulness in expectation:
  - Lu, Sun, and Zhou (`arXiv:2210.06507v1`, October 2022) improved the general-signal SOS upper bound from $4$ to $3.315$ under truthfulness in expectation.
  - Loiseau, Mauras, and Xu (`arXiv:2603.18668v1`, EC 2026) proved that the binary-signal $2$-approximation admits a *universally truthful* implementation.
  - Michal Feldman (`arXiv:2612.01633v1`, December 1, 2026) improved the general-signal SOS upper bound from $3.315$ to $3$ (via a deterministic/universally truthful mechanism) and proved that **no universally truthful** mechanism can achieve better than a $3$-approximation for $n \ge 3$ bidders with general (non-binary) SOS valuations. However, Feldman explicitly notes (`interdependent_values_clean.tex` L404–407, L2317–2319, and Appendix `app:rival-tie`) that under **truthfulness in expectation** (the exact randomized ex-post IC-IR model of Amer and Talgam-Cohen `arXiv:2107.08806v1`, Section 2.1), the optimal approximation ratio beyond binary signals remains **open in $[2, 3]$**.

## Sources

- Ameer Amer and Inbal Talgam-Cohen (2021), *Auctions with Interdependence and SOS: Improved Approximation* ([arXiv:2107.08806v1](https://arxiv.org/abs/2107.08806)), Section 2.1 and Appendix.
- Pinyan Lu, Enze Sun, and Chenghan Zhou (2022), *Better Approximation for Interdependent SOS Valuations* ([arXiv:2210.06507v1](https://arxiv.org/abs/2210.06507)).
- Patrick Loiseau, Simon Mauras, and Minrui Xu (2026), *Complexity of Auctions with Interdependence* ([arXiv:2603.18668v1](https://arxiv.org/abs/2603.18668), EC 2026).
- Michal Feldman (2026), *When Your Signal Matters to a Rival: Truthful Auctions with Interdependent Values* ([arXiv:2612.01633v1](https://arxiv.org/abs/2612.01633)).
