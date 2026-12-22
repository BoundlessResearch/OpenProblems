# Is there a polynomial-time $o(\rho)$-approximation algorithm for Shortest Common Supersequence over an alphabet of size $\rho$?

## Question

Given a nonempty finite list of strings over an alphabet of size $\rho$, the Shortest Common Supersequence (SCS) problem asks for a shortest string containing every input string as a (not necessarily contiguous) subsequence. Is there a polynomial-time algorithm that always outputs a common supersequence of length at most $r(\rho)\cdot\mathrm{OPT}$ for some function $r(\rho) = o(\rho)$?

## Known

Das and Sun ("Almost Tight Approximation Hardness and Online Algorithms for Resource Scheduling", `arXiv:2509.01086`, §1.1; part of this work has been presented in SPAA 2025) state verbatim: *"The current best polytime approximation ratio for SCS is ρ, even if the alphabet size ρ is a fixed constant [45]. Finding a polynomial-time o(ρ)-approximation algorithm for SCS is a long standing open problem."*

The ratio $\rho$ is due to Jiang and Li ("On the approximation of shortest common supersequences and longest common subsequences", *SIAM J. Comput.* 1995); SCS is $\mathsf{NP}$-hard even over a binary alphabet. Das and Sun show (§1 & §1.1) that, for fixed $\rho$, a polynomial-time $o(\log t_{\max})$-approximation for resource scheduling with maximum job size $t_{\max} = 2^{\rho}$ (so $\log t_{\max} = \rho$), even if there is only one resource type, would yield a polynomial-time $o(\rho)$-approximation for SCS on an alphabet of size $\rho$.

Searches in December 2026 found no unconditional $o(\rho)$ algorithm. The record uses the uniform reading: one algorithm for all $\rho$ with ratio $o(\rho)$. Related site entries (different problems): shortest common supersequence of all permutations (`CS-E-IR-0024`) and shortest superpermutations for contiguous substrings (`CS-E-IR-0018`).

## Sources

- [Das & Sun, Almost Tight Approximation Hardness and Online Algorithms for Resource Scheduling (arXiv:2509.01086)](https://arxiv.org/abs/2509.01086)
