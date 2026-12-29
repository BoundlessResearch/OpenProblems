# Exact Complexity of Realizing a Pair of Directed Permutation Disorder Measures

## Question

For a permutation $\pi \in S(n)$ ($n \ge 2$) of $\{1, 2, \dots, n\}$, define its $x$-difference sequence and $y$-difference sequence by
$$\Delta_x(\pi) = (|\pi(2) - \pi(1)|, \dots, |\pi(n) - \pi(n-1)|), \qquad \Delta_y(\pi) = \Delta_x(\pi^{-1}),$$
and define its additive $x$-disorder and additive $y$-disorder by
$$\delta_x^+(\pi) = \sum_{i=1}^{n-1} |\pi(i+1) - \pi(i)|, \qquad \delta_y^+(\pi) = \sum_{v=1}^{n-1} |\pi^{-1}(v+1) - \pi^{-1}(v)|.$$

Given two positive integers $d_x$ and $d_y$, what is the exact computational complexity of deciding whether there exists a permutation $\pi \in \bigcup_{n \ge 2} S(n)$ such that $\delta_x^+(\pi) = d_x$ and $\delta_y^+(\pi) = d_y$ (and similarly for fixed $n$, or in the diagonal case $d_x = d_y$)? In particular, is the decision problem in $\mathrm{P}$ or $\mathrm{NP}$-hard?

## Known

- **Single-disorder characterization (Bulteau, Giraudo, and Vialette, CPM 2021, Section 3):** For every $n \ge 2$, the achievable values of $\delta_x^+(\pi)$ (and identically $\delta_y^+(\pi)$) over $\pi \in S(n)$ are precisely the integers in $[n - 1, \lfloor n^2/2 \rfloor - 1]$, and for any valid $(n, d_x)$ a witnessing permutation $\pi \in S(n)$ with $\delta_x^+(\pi) = d_x$ can be constructed in $O(n)$ time (Theorem 10). Note also that $\delta_x^+(\pi) \ge n - 1$ and $\delta_y^+(\pi) \ge n - 1$ automatically imply $n \le \min(d_x, d_y) + 1$.
- **Difference-sequence reconstruction (De Biasi, 2014):** Given the full $(n-1)$-tuple $\Delta_x(\pi) = D_x$, deciding whether there exists $\pi \in S(n)$ realizing $D_x$ is $\mathrm{NP}$-complete (while the joint version given $(D_x, D_y)$ is also noted as open in CPM 2021 Section 4, Question 2).
- **Joint distribution and follow-up work:** Bulteau, Giraudo, and Vialette (CPM 2021, Table 3 and Figures 5--6) tabulate $(d_x, d_y)$ for $n = 4$ and inspect the joint distribution for $n \le 11$ and random samples up to $n = 100$. Follow-up work by Fried (`arXiv:2208.03788v4`, 2022--2023) studies the maximum walk-length disorder number $M(G)$ on graphs (resolving grid graphs $P_m \times P_n$), leaving the algorithmic complexity of joint $(d_x, d_y)$ realization open.
- **Lean 4 formalization note:** Staged prose-only; the source question asks for the exact complexity classification ("how hard is the problem...") for $(d_x, d_y)$ rather than asserting a one-sided membership in $\mathrm{P}$, and the supplied `Domain5_DatabasesDMIR.lean` (`db1113_open_problem`) alters the input to fix $n$ and uses a `Nat.log2(n + dx + dy + 2)^k` budget (polylogarithmic in $n$) to assert polynomial-time solvability in binary bit-length.

## Sources

- Laurent Bulteau, Samuele Giraudo, and Stéphane Vialette, *Disorders and Permutations*, 32nd Annual Symposium on Combinatorial Pattern Matching (CPM 2021), LIPIcs Vol. 191, Article 11, pp. 11:1--11:15, DOI [`10.4230/LIPIcs.CPM.2021.11`](https://doi.org/10.4230/LIPIcs.CPM.2021.11), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol191-cpm2021/LIPIcs.CPM.2021.11/LIPIcs.CPM.2021.11.pdf).
- Marco De Biasi, *Permutation Reconstruction from Differences*, *The Electronic Journal of Combinatorics* 21(4) (2014), Paper #P4.3.
- Sela Fried, *The disorder number of a graph*, [`arXiv:2208.03788v4`](https://arxiv.org/abs/2208.03788) (2022--2023).
