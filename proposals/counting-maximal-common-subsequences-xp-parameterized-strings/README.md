# Is counting maximal common subsequences ($\#\mathrm{MCS}$) in XP when parameterized by the number of strings $k$?

## Question

A maximal common subsequence (MCS) of a set $S=\{s_1,\dots,s_k\}$ of strings is a common subsequence of all of them that is not a (not-necessarily-contiguous) subsequence of any strictly longer common subsequence. Let $\#\mathrm{MCS}(S)$ be the number of distinct maximal common subsequences of $S$. Treating the number of strings $k$ as a parameter, is there an algorithm that computes $\#\mathrm{MCS}(S)$ in XP time, i.e. in time $f(k)\cdot N^{g(k)}$ where $N$ is the input size and $f,g$ depend only on $k$?

In `Statement.lean`, input alphabet symbols are required to fit in a machine word (`a < 2 ^ w` where `w = stdWordBits enc.length`), ensuring `initWordRAM` does not truncate input symbols and `enc.length` is polynomially related to total input bit-length.

## Known

Giovanni Buzzega, Alessio Conte, Yasuaki Kobayashi, Kazuhiro Kurita, and Giulia Punzi ("The Complexity of Maximal Common Subsequence Enumeration", *Proc. ACM Manag. Data* 3(2), 115:1–115:19, PODS 2025, doi:10.1145/3725252; arXiv:2504.04757) prove that MCS Counting is $\#\mathsf{P}$-complete even on binary strings when $k$ is unbounded, and give an XP-delay enumeration algorithm when parameterized by the number of strings $k$. In Section 6, they state verbatim: *"However, it remains open whether efficient algorithms exist for MCS Counting or MCS indexing when the number of strings is treated as a parameter..."*

For the two-string case ($k = 2$), Conte, Grossi, Punzi, and Uno (ISAAC 2023, arXiv:2307.13695) construct a polynomial-size MDAG allowing polynomial-time $\#\mathrm{MCS}$ counting. Checked 2025–2026 related work—including McDag (*Algorithms for Molecular Biology* 20(1):6, 2025)—does not resolve XP-time $\#\mathrm{MCS}$ counting for general parameterized $k$ as of December 2026. Related site entries concern the *longest* common subsequence, a different object: CS-E-IR-0002 and CS-J-CB-0001 (variance / expectation of the LCS of random strings) and CS-E-IR-0030 (subquadratic constant-factor LCS approximation).

## Sources

- [The Complexity of Maximal Common Subsequence Enumeration (PODS 2025, doi:10.1145/3725252)](https://arxiv.org/abs/2504.04757)
- [Conte, Grossi, Punzi & Uno, ISAAC 2023 (arXiv:2307.13695)](https://arxiv.org/abs/2307.13695)
