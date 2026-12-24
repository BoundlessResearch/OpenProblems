# Is the greedy LZ-End parsing within a constant factor of an optimal LZ-End parsing?

## Question

An LZ-End-like parsing of a string $w$ is a factorization $w=q_1\cdots q_z$ in which each phrase $q_i$ is either a single symbol that occurs in $w$ for the first time, or a suffix of $q_1\cdots q_j$ for some $j<i$. Let $z_{\mathrm{end}}(w)$ be the minimum number of phrases of such a parsing, and $z_e(w)$ the number of phrases of the greedy LZ-End parsing, in which every phrase is the longest admissible one. Is there a constant $c$ with $z_e(w)\le c\,z_{\mathrm{end}}(w)$ for all strings $w$?

## Known

Bannai, Funakoshi, Kurita, Nakashima, Seto and Uno (Optimal LZ-End Parsing Is Hard, CPM 2023, arXiv:2302.02586) prove that computing $z_{\mathrm{end}}$ is NP-hard (by reduction from vertex cover), give a MAX-SAT formulation, and show that $z_e/z_{\mathrm{end}}$ approaches 2 for a family of strings. Conclusion: "We conjecture that there exists a constant upper bound (i.e., ze/zend <= c for any strings where c is a constant)." They note that a family with ratio above 2 or unbounded ratio would refute the Kreft–Navarro conjecture $z_e\le2z_{no}$ (site entry CS-E-IR-0017); conversely, since $z_{no}\le z_{\mathrm{end}}$, that conjecture would imply this one with $c=2$. The paper uses the LZ-End variant without an explicit trailing symbol and states that its results also hold for the original version. Re-checked in December 2026: arXiv searches with several phrasings (including title searches), a web search, and the OpenAI and Valency bulk-claim lists found no resolution or claim. Related site entries: CS-E-IR-0017 (LZ-End versus non-overlapping LZ77) and CS-E-IR-0040 (greedy LZ-Begin-End).

## Sources

- [Optimal LZ-End Parsing Is Hard](https://arxiv.org/abs/2302.02586)
