# Is Group Isomorphism, for groups given by Cayley tables, in $\mathsf{AC}^0$?

## Question

Given two groups of order $N$ by their multiplication tables, decide whether they are isomorphic. Is this problem decided by constant-depth, polynomial-size circuits of unbounded fan-in AND, OR and NOT gates ($\mathsf{AC}^0$)? By default the class is DLOGTIME-uniform $\mathsf{AC}^0$ (matching `arXiv:2608.26257v1`), while the expected answer is no even for non-uniform $\mathsf{AC}^0$.

## Known

Grochow, Kardeş and Levet (Group Isomorphism and the Polylogarithmic-Time Hierarchy: Depth-2½ Circuits and Lower Bounds, arXiv:2608.26257v1, August 2026; ECCC TR26-165, Revision #1, 28 October 2026) write in the introduction: "From the parallel complexity perspective, the analogous big question is: Is Group Isomorphism in AC0?" and "We would be shocked if Group Isomorphism were in AC0." Known: the problem is in quasi-$\mathsf{AC}^0$ (Collins, Grochow, Levet and Weiß, *TheoretiCS* Vol. 4, 2025, arXiv:2402.00133, giving depth-3½ and size $n^{O(\log n)}$; also via Nies and Tent, Observation 1.5 of arXiv:2608.26257v1); the paper gives uniform depth-2½ circuits of quasipolynomial size (larger than $n^{O(\log n)}$) and proves that both uniform and non-uniform depth-2 circuits need size $|G|^{\Omega(\log|G|)}$ (Theorem A), with exponential lower bounds for DNFs and quasipolynomial ones for $\mathsf{CNF}\circ\mathsf{XOR}$ circuits (added in ECCC TR26-165 Revision #1). Standard $\mathsf{AC}^0$ reductions from Parity or Majority cannot work, because of the Chattopadhyay–Torán–Wagner (2013) upper bound ($\exists^{\log^2 n}\mathsf{FOLL}\cap\exists^{\log^2 n}\mathsf{L}$). Since $\mathsf{AC}^0\subseteq\mathsf P$, a negative answer is not affected by polynomial-time algorithms; see CS-F-CPLX-0007 for the sequential-time question (including a 2026 manuscript claiming polynomial time). Re-checked in December 2026: arXiv searches, ECCC, and web searches found no resolution or claim for $\mathsf{AC}^0$.

## Sources

- [Group Isomorphism and the Polylogarithmic-Time Hierarchy: Depth-2½ Circuits and Lower Bounds](https://arxiv.org/abs/2608.26257)
- [Group Isomorphism and the Polylogarithmic-Time Hierarchy: Depth-2½ Circuits and Lower Bounds (ECCC TR26-165 Rev. #1)](https://eccc.weizmann.ac.il/report/2026/165/)
