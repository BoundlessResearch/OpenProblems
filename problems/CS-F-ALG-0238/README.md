# Sub-Cubic Complexity of Computing the Oriented Dilation of a Euclidean Graph

## Question

An **oriented Euclidean graph** $G = (P, E)$ consists of $n$ points $P \subset \mathbb{R}^2$ and a set of directed edges $E$ containing at most one directed edge between any pair of distinct points (no anti-parallel edges), where each edge $(u, v) \in E$ has weight equal to the Euclidean distance $\|u - v\|_2$. The **oriented dilation** (or stretch factor) of $\vec{G}$ is
$$\operatorname{odil}(\vec{G}) = \max_{p, q \in P,\, p \neq q} \frac{|C_{\vec{G}}(p, q)|}{|\Delta^*(p, q)|},$$
where $|C_{\vec{G}}(p, q)|$ is the length of the shortest oriented closed walk in $\vec{G}$ containing $p$ and $q$, and $|\Delta^*(p, q)|$ is the perimeter of the minimum-perimeter triangle in $P$ containing $p$ and $q$.

**Open Problem (Buchin, Kalb, Maheshwari, Odak, Rehs, Smid, and Wong, SoCG 2025, Section 6):** Is computing the exact oriented dilation of an $n$-vertex Euclidean graph strictly easier than for general metric graphs—specifically, does there exist a truly sub-cubic $O(n^{3 - \varepsilon})$-time algorithm (for some constant $\varepsilon > 0$), or is the problem APSP-hard even in the Euclidean plane?

## Known

From the source abstract (DOI:10.4230/LIPIcs.SoCG.2025.27):

> "The oriented dilation of a graph G is the minimum t for which G is an oriented t-spanner."


- **APSP-hardness for general metric graphs:** Buchin et al. (SoCG 2025) proved via a sub-cubic reduction from `MinimumTriangle` that computing the exact oriented dilation of an $n$-vertex general metric graph is APSP-hard, ruling out truly sub-cubic algorithms under the APSP hypothesis, while naive computation takes $O(n^3)$ time.
- **Why the Euclidean case may be easier:** As the authors note in Section 6, their APSP-hardness reduction is bottlenecked by finding a minimum-perimeter triangle in a general metric, whereas in Euclidean graphs the minimum-perimeter triangle containing two given points can be found in $o(n)$ time. They also provide sub-cubic approximation algorithms in the Euclidean setting.
- **Status:** Open through December 2026 (also reaffirmed as open in Antonia Kalb's dissertation on oriented spanners).

## Sources

- Kevin Buchin, Antonia Kalb, Anil Maheshwari, Saeed Odak, Carolin Rehs, Michiel Smid, and Sampson Wong, *Computing Oriented Spanners and Their Dilation*, SoCG 2025, LIPIcs Vol. 332, Article 27, pp. 27:1–27:17, [`LIPIcs.SoCG.2025.27`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/LIPIcs.SoCG.2025.27/LIPIcs.SoCG.2025.27.pdf) (Section 6).
