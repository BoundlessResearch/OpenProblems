# Is the greedy LZ-End parsing within a constant factor of an optimal LZ-End parsing?

## Question

An LZ-End-like parsing of a string $w$ is a factorization $w=q_1\cdots q_z$ in which each phrase $q_i$ is either a single symbol that occurs in $w$ for the first time, or a suffix of $q_1\cdots q_j$ for some $j<i$. Let $z_{\mathrm{end}}(w)$ be the minimum number of phrases of such a parsing, and $z_e(w)$ the number of phrases of the greedy LZ-End parsing, in which every phrase is the longest admissible one. Is there a constant $c$ with $z_e(w)\le c\,z_{\mathrm{end}}(w)$ for all strings $w$?

## Known

Bannai, Funakoshi, Kurita, Nakashima, Seto and Uno (Optimal LZ-End Parsing Is Hard, CPM 2023, LIPIcs Vol. 259, 3:1–3:11; arXiv:2302.02586) prove that computing $z_{\mathrm{end}}$ is NP-hard (by reduction from vertex cover), give a MAX-SAT formulation, and show that $z_e/z_{\mathrm{end}}$ approaches 2 for a family of strings. Conclusion: "We conjecture that there exists a constant upper bound (i.e., $z_e/z_{\mathrm{end}} \le c$ for any strings where $c$ is a constant)." They note that a family with ratio above 2 or unbounded ratio would refute the Kreft–Navarro conjecture $z_e\le2z_{\mathrm{no}}$ (site entry CS-E-IR-0017); conversely, since $z_{\mathrm{no}}\le z_{\mathrm{end}}$, that conjecture would imply this one with $c=2$. Gawrychowski, Kosche and Manea (SPIRE 2023, LNCS 14240, pp. 253–259) improved the greedy LZ-End upper bound to $z_e = O(z\log^2 n/\log\log n)$ (which gives only $O(\log^2 n/\log\log n)$ against $z_{\mathrm{end}}$). Bille, Gørtz, Jessen, Li, Tarnow and Zhou (arXiv:2610.32818, October 2026) prove a logarithmic separation between LZ77 and LZ-End, refuting the Kreft–Navarro conjecture (CS-E-IR-0017, currently marked claimed), without resolving $z_e/z_{\mathrm{end}}$. The paper uses the LZ-End variant without an explicit trailing symbol and states that its results also hold for the original version. Re-checked in December 2026: arXiv searches, a web search, and bulk-claim lists found no resolution or claim for $z_e/z_{\mathrm{end}}$. Related site entries: CS-E-IR-0017 (LZ-End versus non-overlapping LZ77) and CS-E-IR-0040 (greedy LZ-Begin-End).

## Sources

- [Optimal LZ-End Parsing Is Hard](https://arxiv.org/abs/2302.02586)
- [Optimal LZ-End Parsing Is Hard (CPM 2023, LIPIcs 259)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CPM.2023.3)
- [Logarithmic Separation between LZ77 and LZ-End and Grammar Compression](https://arxiv.org/abs/2610.32818)
