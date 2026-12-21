# Is counting maximal common subsequences ($\#\mathrm{MCS}$) in XP when parameterized by the number of strings $k$?

## Question

A maximal common subsequence (MCS) of a set $S=\{s_1,\dots,s_k\}$ of strings is a common subsequence of all of them that is not a (not-necessarily-contiguous) subsequence of any strictly longer common subsequence. Let $\#\mathrm{MCS}(S)$ be the number of distinct maximal common subsequences of $S$. Treating the number of strings $k$ as a parameter, is there an algorithm that computes $\#\mathrm{MCS}(S)$ in XP time, i.e. in time $f(k)\cdot N^{g(k)}$ where $N$ is the input size and $f,g$ depend only on $k$?

In `Statement.lean`, input alphabet symbols are required to fit in a standard input word (`a < 2 ^ stdWordBits enc.length`), and the Word-RAM word size scales as `w := stdWordBits (enc.length + timeLimit)` with computable time-bound functions `cMul, cExp` (`Nat.Partrec`), so the machine can address up to `O(N^{g(k)})` workspace (matching unrestricted XP, rather than an artificial `O(N^{64} log N)` cap) without leaking uncomputable bits into word width.

## Known

Giovanni Buzzega, Alessio Conte, Yasuaki Kobayashi, Kazuhiro Kurita, and Giulia Punzi ("The Complexity of Maximal Common Subsequence Enumeration", *Proc. ACM Manag. Data* 3(2), 115:1–115:19, PODS 2025, doi:10.1145/3725252; arXiv:2504.04757) prove that MCS Counting is $\#\mathsf{P}$-complete even on binary strings when $k$ is unbounded, and give an XP-delay enumeration algorithm when parameterized by the number of strings $k$. In Section 6 ("Conclusion", p. 17), the final sentence states verbatim: *"However, it remains open whether efficient algorithms exist for MCS Counting or MCS indexing when the number of strings is treated as a parameter, as well as whether we can perform efficient assessment (for $z$ polynomial in the input size) in the case of binary strings."* (Immediately followed by Acknowledgments.)

For the two-string case ($k = 2$), Alessio Conte, Roberto Grossi, Giulia Punzi, and Takeaki Uno ("A Compact DAG for Storing and Searching Maximal Common Subsequences", ISAAC 2023, LIPIcs Vol. 283, pp. 21:1–21:15, doi:10.4230/LIPIcs.ISAAC.2023.21, arXiv:2307.13695) construct a polynomial-size MDAG allowing polynomial-time $\#\mathrm{MCS}$ counting. Checked 2025–2026 related work—including Buzzega, Conte, Grossi, and Punzi (McDag, *Algorithms for Molecular Biology* 20(1):6, 2025, doi:10.1186/s13015-025-00271-z), Hirota and Sakai (*TCS* 1048:115360, 2025, for $k=2$), arXiv:2603.22591, and arXiv:2612.18682—does not resolve XP-time $\#\mathrm{MCS}$ counting for general parameterized $k$ as of December 2026. Related site entries concern the *longest* common subsequence, a different object: CS-E-IR-0002 and CS-J-CB-0001 (variance / expectation of the LCS of random strings) and CS-E-IR-0030 (subquadratic constant-factor LCS approximation).

## Sources

- [The Complexity of Maximal Common Subsequence Enumeration (PODS 2025, doi:10.1145/3725252)](https://arxiv.org/abs/2504.04757)
- [A Compact DAG for Storing and Searching Maximal Common Subsequences (ISAAC 2023, doi:10.4230/LIPIcs.ISAAC.2023.21)](https://arxiv.org/abs/2307.13695)
