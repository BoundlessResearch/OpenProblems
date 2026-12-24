# Is Group Isomorphism, for groups given by Cayley tables, in $\mathsf{AC}^0$?

## Question

Given two groups of order $N$ by their multiplication tables, decide whether they are isomorphic. Is this problem decided by constant-depth, polynomial-size circuits of unbounded fan-in AND, OR and NOT gates ($\mathsf{AC}^0$)? The expected answer is no.

## Known

Grochow, Kardeş and Levet (Group Isomorphism and the Polylogarithmic-Time Hierarchy: Depth-2½ Circuits and Lower Bounds, arXiv:2608.26257v2, October 2026) write in the introduction: "From the parallel complexity perspective, the analogous big question is: Is Group Isomorphism in AC0?" and "We would be shocked if Group Isomorphism were in AC0." Known: the problem is in quasi-$\mathsf{AC}^0$ (Collins, Grochow, Levet and Weiß; also via Nies and Tent); the paper gives uniform depth-2½ circuits of quasipolynomial size and proves that depth-2 circuits need size $|G|^{\Omega(\log|G|)}$ (Theorem A), with exponential lower bounds for DNFs and quasipolynomial ones for CNF∘XOR circuits. Standard $\mathsf{AC}^0$ reductions from Parity or Majority cannot work, because of the Chattopadhyay–Torán–Wagner upper bound. In the paper, circuit classes are uniform unless noted otherwise. Since $\mathsf{AC}^0\subseteq\mathsf P$, a negative answer is not affected by polynomial-time algorithms; see CS-F-CPLX-0007 for the sequential-time question (including a 2026 manuscript claiming polynomial time). Re-checked in December 2026: arXiv searches with several phrasings (including title searches), a web search, and the OpenAI and Valency bulk-claim lists found no resolution or claim.

## Sources

- [Group Isomorphism and the Polylogarithmic-Time Hierarchy: Depth-2½ Circuits and Lower Bounds](https://arxiv.org/abs/2608.26257)
