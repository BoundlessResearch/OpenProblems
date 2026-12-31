# Succinct data structures with constant-time queries for $k$-proper, $k$-improper, and circular-arc graphs

## Question

Do there exist succinct data structures (using $B(n) + o(B(n))$ bits of space, where $B(n)$ is the information-theoretic minimum for the graph class) for $k$-proper interval graphs, $k$-improper interval graphs, and circular-arc graphs that support standard navigation queries (`degree`, `adjacent`, `neighbor`, and shortest path `spath`) in $O(1)$ worst-case time?

## Known

From the source abstract (arXiv:1902.09228):

> "We consider the problem of designing succinct data structures for interval graphs with $n$ vertices while supporting degree, adjacency, neighborhood and shortest path queries in optimal time in the $\Theta(\log n)$-bit word RAM model."


- Acan, Chakraborty, Jo, and Satti (2019/2021) gave succinct representations for $k$-proper, $k$-improper, and circular-arc graphs with super-constant query times (for circular-arc graphs, $O(1)$ `adjacent` requires an extra $n \lceil \log n \rceil$ bits for `degree`, while succinct space yields $O(\log \log n)$ / super-constant queries for `degree` and `neighbor`).
- He, Munro, Nekrich, and Wild (ISAAC 2020) obtained succinct circular-arc representations with $O(\log n / \log \log n)$ time for `adjacent` and `degree`, or $O(1)$ `adjacent` with $O(\mathrm{degree}(v)+1)$ `degree`.
- Acan et al. (2020) and Chakraborty et al. (2023) leave $O(1)$-time succinct queries for $k$-(im)proper and circular-arc graphs open.

## Sources

- Hüseyin Acan, Sankardeep Chakraborty, Seungbum Jo, and Srinivasa Rao Satti, "Succinct Data Structures for Families of Interval Graphs", [arXiv:1902.09228](https://arxiv.org/abs/1902.09228), Apr 2020 (Algorithmica 2021), Section 7.
- Meng He, J. Ian Munro, Yakov Nekrich, and Sebastian Wild, "Distance Oracles for Interval Graphs via breadth-first rank/select in succinct trees", [arXiv:2005.07644](https://arxiv.org/abs/2005.07644), ISAAC 2020.
