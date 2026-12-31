# Kobon Triangle Problem: Exact Maximum Number of Non-Overlapping Triangles Formed by $n$ Lines

## Question

For every integer $n \ge 3$, what is the maximum number $N(n)$ of non-overlapping triangular regions that can be formed by an arrangement of $n$ straight lines in the Euclidean plane? In particular, does the Clément–Bader upper bound
$$K(n) = \begin{cases} \lfloor n(n-2)/3 \rfloor & \text{if } n \not\equiv 0, 2 \pmod{6}, \\ \lfloor n(n-2)/3 \rfloor - 1 & \text{if } n \equiv 0, 2 \pmod{6} \end{cases}$$
hold with equality for all $n \ge 3$, or are there infinitely many $n$ where $N(n) < K(n)$?

## Known

Proposed by Kobon Fujimura (1978), Saburo Tamura proved $N(n) \le \lfloor n(n-2)/3 \rfloor$ and Gilles Clément and Johannes Bader (2007) tightened this by 1 for $n \equiv 0, 2 \pmod 6$. Exact values are known for $n \le 9$, $n = 13, 15, 17$ (and infinite residue families constructed via Forgács–Stinson / SAT-aided arrangements, e.g., $n=10,11,12$ remain open or tight only in special cases).

From the source abstract (arXiv:2507.07951):

> "We present new methods and results for constructing optimal Kobon triangle arrangements."

Indexed in `BoundlessResearch/Awesome-Open-Problem-Lists` under **Research Problems in Discrete Geometry (Brass–Moser–Pach) / Open Problem Garden**.

## Sources

- [Constructing Optimal Kobon Triangle Arrangements via Table Encoding, SAT Solving, and Heuristic Straightening](https://arxiv.org/abs/2507.07951) (arXiv:2507.07951)
- [Research Problems in Discrete Geometry (Brass–Moser–Pach) / Open Problem Garden](https://www.openproblemgarden.org/)
