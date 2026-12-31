# Tight Time Exponent for Dynamic Skyline Points Counting in Even Dimensions d >= 4

## Question

Given a finite point set $P \subseteq \mathbb{R}^d$, a point $p \in P$ is a **skyline point** (Pareto-optimal point) if no other point $q \in P$ dominates $p$ coordinatewise ($p_i \le q_i$ for all $i \in [d]$). In **Dynamic Skyline Points Counting**, a data structure maintains a dynamic set $P \subseteq \mathbb{R}^d$ of at most $n$ points under insertions and deletions and answers queries for the number of skyline points currently in $P$.

In the **semi-online** model (where the deletion time of each inserted point is revealed upon insertion), adapting Chan's data structure solves Skyline Points Counting in odd dimensions $d = 2k - 1$ ($k \ge 2$) in $\widetilde{O}(n^{1 - 1/k})$ amortized time per update, and Jin and Xu prove a matching conditional lower bound ruling out $\mathrm{poly}(n)$ preprocessing and $O(n^{1 - 1/k - \varepsilon})$ amortized update and query time under the $\mathrm{OuMv}_k$ hypothesis. However, for even dimensions $d = 2k \ge 4$ (beginning at $d = 4$, where known bounds leave a gap between the $d=3$ exponent $1/2$ and the $d=5$ exponent $2/3$ in the semi-online setting, and no sublinear fully dynamic algorithm is known for any $d \ge 4$), the tight exponent remains open.

**Open Problem (`arXiv:2202.11250`, Section 1.4):** Determine the correct update/query time exponent for Dynamic Skyline Points Counting in even dimensions $d \ge 4$ (both in the semi-online and fully dynamic models).

## Known

From the source abstract (arXiv:2202.11250):

> "The main theme of this paper is using $k$-dimensional generalizations of the combinatorial Boolean Matrix Multiplication (BMM) hypothesis and the closely-related Online Matrix Vector Multiplication (OMv) hypothesis to prove new tight conditional lower bounds for dynamic problems."


- **Low dimensions ($d \le 3$):** For $d \le 2$, Overmars and van Leeuwen (1981) solve Dynamic Skyline Points Counting in $\mathrm{polylog}(n)$ amortized time per update. For $d = 3$, Chan (2020) achieves $\widetilde{O}(n)$ preprocessing and $\widetilde{O}(n^{2/3})$ amortized update time in the fully dynamic model, while semi-online updates take $\widetilde{O}(n^{1/2})$ time (Chan 2003); Dallant and Iacono (2021) and Jin and Xu (2022) prove a conditional $\Omega(n^{1/2 - o(1)})$ lower bound for $d = 3$ under $\mathrm{OMv}$ and $\Omega(n^{1/3 - o(1)})$ under $\mathrm{3SUM}$.
- **Odd dimensions $d = 2k - 1 \ge 3$:** Jin and Xu (`arXiv:2202.11250`, Theorem 1.10) settle the semi-online exponent at $1 - 1/k$ under the $\mathrm{OuMv}_k$ hypothesis (matching the $\widetilde{O}(n^{1 - 1/k})$ upper bound via Chan 2003), ruling out $\mathrm{poly}(n)$ preprocessing with $O(n^{1 - 1/k - \varepsilon})$ update and query time for any $\varepsilon > 0$.
- **Even dimensions $d \ge 4$:** No non-trivial upper bound is known for fully dynamic Skyline Points Counting when $d > 3$ (`arXiv:2202.11250`, Section 1.4), and even in the semi-online model the tight exponent for $d = 4$ (between $1/2$ and $2/3$) and general $d = 2k \ge 4$ remains open.

## Sources

- Ce Jin and Yinzhan Xu, "Tight Dynamic Problem Lower Bounds from Generalized BMM and OMv", in *STOC 2022*, [arXiv:2202.11250](https://arxiv.org/abs/2202.11250), Feb 22, 2022, Section 1.4 and Section 6.1.
- Timothy M. Chan, "Dynamic Geometric Data Structures via Shallow Cuttings", *SoCG / Discrete & Computational Geometry* (2020), and "Semi-Online Maintenance of Geometric Optima and Measures", *SODA* (2003).
