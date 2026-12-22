# Is aggregated deletion propagation for full self-join-free conjunctive queries fixed-parameter tractable in $k$?

## Question

Under **data complexity** (fixing a full self-join-free conjunctive query $Q$ under **set semantics**, with all relations endogenous and unit-cost/unweighted tuple deletions), the Aggregated Deletion Propagation ($\mathrm{ADP}$) decision problem takes as input a finite database $D$ and integers $k \ge 1$ and $b \ge 0$, and asks whether deleting at most $b$ input tuples from $D$ removes at least $k$ tuples from the output $Q(D)$. (Note: under *combined complexity* where $Q$ is part of the input, even $k=1, b=|D|$ is $\mathsf{NP}$-complete and $\mathsf{W}[1]$-complete in $|Q|$; also note Makhija and Gatterbauer (2025, Def. 4.4) swap the parameter names for output vs. input budgets.) For every fixed full self-join-free conjunctive query $Q$, is $\mathrm{ADP}$ fixed-parameter tractable in $k$—that is, solvable in time $f_Q(k)\cdot |D|^{c_Q}$ where the polynomial exponent $c_Q$ is independent of $k$ (or, more broadly, what is the FPT vs. $\mathsf{W}[1]$-hardness dichotomy across fixed full self-join-free CQs)?

## Known

Xiao Hu, Shouzhuo Sun, Shweta Patwa, Debmalya Panigrahi, and Sudeepa Roy ("Aggregated Deletion Propagation for Counting Conjunctive Query Answers", *PVLDB* 14(2):228–240, 2020, doi:10.14778/3425879.3425892; arXiv:2010.08694, extending arXiv:1907.10125 on full self-join-free CQs while arXiv:2010.08694 also studies arbitrary self-join-free CQs) give, for every fixed full self-join-free CQ $Q$ and fixed $k$ (number of output tuples removed), a polynomial-time algorithm running in time $|D|^{O(k)}$. On p. 27 (final sentence of the conclusion), they state verbatim: *"A related question is that of the parameterized complexity of ADP with respect to $k$ for full CQs. While we showed that ADP admits a poly-time algorithm for fixed $k$, obtaining an FPT algorithm for the problem remains open."*

ADP is related to but distinct from query resilience (e.g., site entry CS-F-GRPH-0484 on regular-path-query resilience). Neha Makhija and Wolfgang Gatterbauer (*PVLDB* 18(8):2667–2680, 2025, doi:10.14778/3742728.3742756, arXiv:2411.17603) formulate a unified ILP framework identifying query classes where the LP relaxation is integral (LP = ILP), which yields polynomial-time solvability on those classes without resolving FPT vs. $\mathsf{W}[1]$-hardness of ADP in $k$ for general full self-join-free CQs. arXiv and web searches through December 2026 found no resolution.

## Sources

- [Aggregated Deletion Propagation for Counting Conjunctive Query Answers (arXiv:2010.08694)](https://arxiv.org/abs/2010.08694)
- [PVLDB 14(2):228–240, 2020 (doi:10.14778/3425879.3425892)](https://doi.org/10.14778/3425879.3425892)
- [Makhija & Gatterbauer, PVLDB 18(8):2667–2680, 2025 (arXiv:2411.17603, doi:10.14778/3742728.3742756)](https://arxiv.org/abs/2411.17603)
