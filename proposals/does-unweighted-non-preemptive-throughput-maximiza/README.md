# Does unweighted non-preemptive throughput maximization on identical machines admit a PTAS?

## Question

Given $m\ge1$ identical machines and $n$ jobs with integer processing times $p_j>0$, release times $r_j\ge0$ and deadlines $d_j>r_j$, all in binary, a feasible schedule runs a subset of the jobs, each once, non-preemptively on one machine within its window $[r_j,d_j)$, with no two jobs overlapping on the same machine. The goal is to maximize the number $\mathrm{OPT}$ of scheduled jobs. Is there a polynomial-time approximation scheme: for every fixed $\varepsilon>0$, a deterministic polynomial-time algorithm that returns a feasible schedule with at least $\mathrm{OPT}/(1+\varepsilon)$ jobs?

## Known

Tong and Xu (Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization, arXiv:2610.34656, Oct 2026, Sec. 1.2): the problem "is strongly NP-hard already on one machine [KMM24]. Whether it admits a polynomial-time approximation scheme (PTAS), namely a polynomial-time (1 + ε)-approximation for every fixed ε > 0, remains open; APX-hardness, which would exclude such a scheme unless P = NP, has not been established either [AGTW26]." Their algorithms are randomized with expected ratios $17/13+\varepsilon$ (polynomial) and $21/17+\varepsilon$ (pseudopolynomial). Earlier bounds: 2 (Spieksma 1999), $e/(e-1)+\varepsilon$ (Chuzhoy, Ostrovsky and Rabani), $1.551+\varepsilon$ (Im, Li and Moseley), and $4/3+\varepsilon$ / $5/4+\varepsilon$ pseudopolynomial (Armbruster, Grandoni, Tinguely and Wiese, Improved Approximation Algorithms for Non-Preemptive Throughput Maximization, arXiv:2603.29451, who also note that APX-hardness is not known). The newest bound is a randomized $(12/11+\varepsilon)$-approximation in expectation on any number of identical machines in time $n^{O_\varepsilon(1)}\mathrm{poly}(N)$ (Cherniavskii, Koshelev, Kupavskii, Moiseev, Ozhegov and Shekhovtsov, A (12/11+eps)-Approximation for Nonpreemptive Throughput Maximization, arXiv:2611.24201, 18 Nov 2026); it is not a PTAS. A randomized approximation scheme is known when both $m$ and the number of distinct processing times are fixed (Hyatt-Denesik, Rahgoshay and Salavatipour). Related narrower site entry: CS-D-OS-0019 (exact complexity on one machine with job lengths 1 and 2); CS-D-OS-0012/0038/0041 are online variants. arXiv and web searches in December 2026 found no PTAS and no APX-hardness proof.

## Sources

- [Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization](https://arxiv.org/abs/2610.34656)
- [Improved Approximation Algorithms for Non-Preemptive Throughput Maximization](https://arxiv.org/abs/2603.29451)
- [A (12/11+eps)-Approximation for Nonpreemptive Throughput Maximization](https://arxiv.org/abs/2611.24201)
