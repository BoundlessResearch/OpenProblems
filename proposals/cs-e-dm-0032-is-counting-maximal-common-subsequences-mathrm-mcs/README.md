# Is counting maximal common subsequences ($\#\mathrm{MCS}$) in XP when parameterized by the number of strings $k$?

## Question

A maximal common subsequence (MCS) of a set $S=\{s_1,\dots,s_k\}$ of strings is a common subsequence of all of them that is not a (not-necessarily-contiguous) subsequence of any strictly longer common subsequence. Let $\#\mathrm{MCS}(S)$ be the number of distinct maximal common subsequences of $S$. Treating the number of strings $k$ as a parameter, is there an algorithm that computes $\#\mathrm{MCS}(S)$ in XP time, i.e. in time $f(k)\cdot N^{g(k)}$ where $N$ is the input size and $f,g$ depend only on $k$?

## Known

Buzzega, Conte, Kobayashi, Kurita and Punzi (The Complexity of Maximal Common Subsequence Enumeration, arXiv:2504.04757, PODS 2025) give, for a bounded number of strings, an XP-delay algorithm for MCS Enumeration. Their conclusion states that it remains open whether efficient algorithms exist for MCS Counting or MCS Indexing when the number of strings is treated as a parameter (and whether efficient assessment is possible for binary strings). No 2025-2026 resolution. Related site entries concern the LONGEST common subsequence, a different object: CS-E-IR-0002 and CS-J-CB-0001 (variance / expectation of the LCS of random strings) and CS-E-IR-0030 (subquadratic constant-factor LCS approximation).

## Sources

- [The Complexity of Maximal Common Subsequence Enumeration](https://arxiv.org/abs/2504.04757)
