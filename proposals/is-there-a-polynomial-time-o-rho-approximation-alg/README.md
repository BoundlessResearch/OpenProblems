# Is there a polynomial-time $o(\rho)$-approximation algorithm for Shortest Common Supersequence over an alphabet of size $\rho$?

## Question

Given a nonempty finite list of strings over an alphabet of size $\rho$, the Shortest Common Supersequence (SCS) problem asks for a shortest string containing every input string as a (not necessarily contiguous) subsequence. Is there a polynomial-time algorithm that always outputs a common supersequence of length at most $r(\rho)\cdot\mathrm{OPT}$ for some function $r(\rho)=o(\rho)$?

## Known

Das and Sun (Almost Tight Approximation Hardness and Online Algorithms for Resource Scheduling, arXiv:2509.01086): "The current best polytime approximation ratio for SCS is ρ, even if the alphabet size ρ is a fixed constant. Finding a polynomial-time o(ρ)-approximation algorithm for SCS is a long standing open problem." The ratio $\rho$ is due to Jiang and Li (On the approximation of shortest common supersequences and longest common subsequences, SIAM J. Comput. 1995); SCS is NP-hard even over a binary alphabet. Das and Sun show that, for fixed $\rho$, a polynomial-time $o(\log t_{\max})$-approximation for resource scheduling with maximum job size $t_{\max}=2\rho$ would give a polynomial-time $o(\rho)$-approximation for SCS on an alphabet of size $\rho$. Searches in December 2026 found no unconditional $o(\rho)$ algorithm. The record uses the uniform reading: one algorithm for all $\rho$ with ratio $o(\rho)$. Related entry: shortest superpermutations (CS-E-IR-0024), a different problem.

## Sources

- [Almost Tight Approximation Hardness and Online Algorithms for Resource Scheduling](https://arxiv.org/abs/2509.01086)
