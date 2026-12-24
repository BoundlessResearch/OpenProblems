# Is there a concise characterization of the rationalizable preference matrices (the binary-choice-probabilities / linear-ordering polytope)?

## Question

Let $n \ge 2$ candidates be given. A preference matrix is $M = (p_{ij})_{i,j \in [n]}$ with $p_{ii} = 0$, $p_{ij} \ge 0$, and $p_{ij} + p_{ji} = 1$ for $i \ne j$. It is rationalizable if there exists a probability distribution $\mu$ over the $n!$ total orders $\succ$ of $[n]$ with $p_{ij} = \mu(\{\succ : i \succ j\})$ for all $i \ne j$ (equivalently, $M$ lies in the convex hull $P_n \subset \mathbb{R}^{n(n-1)}$ of the $0/1$ vectors $\chi^{\succ} = (\mathbf{1}[i \succ j])_{i \ne j}$, the binary-choice-probabilities polytope, a linear transform of the linear-ordering polytope).

Because deciding membership in $P_n$ is $\mathsf{NP}$-complete (ruling out a $\mathsf{P}$ membership decider unless $\mathsf{P} = \mathsf{NP}$ and ruling out a polynomial-time checkable $\mathsf{coNP}$ facet certificate unless $\mathsf{NP} = \mathsf{coNP}$), the remaining open polyhedral problem asks for an explicit, complete structural facet characterization of $P_n$ for general $n$ (and concretely, completing the full facet description already for $n = 8$).

## Known

Agnes Totschnig, Rohit Vasishta, and Adrian Vetta ("Matrix Rationalization via Partial Orders", `arXiv:2405.20976v1`, May 2024; SAGT 2024, LNCS 15156, pp. 461–479) state in the abstract *"A celebrated open problem asks for a concise characterization of rationalizable preference matrices"* and in Section 1 *"A good characterization of rationalizable preference matrices has eluded the research community for over 60 years."* The problem dates to Guilbaud and Marschak in the 1950s.

On the polyhedral side, the triangle inequalities $p_{ij} \le p_{ik} + p_{kj}$ are necessary and sufficient for $n \le 5$ and fail for $n \ge 6$. Complete facet descriptions are known for $n = 6$ ($550$ facets) and $n = 7$ ($87{,}472$ facets), while for $n = 8$ Christof and Reinelt (1996) found at least $488{,}602{,}996$ facets and the 2014 PANDA update recorded in SMAPO raised this to $488{,}875{,}156$ facets in $12{,}241$ symmetry classes (still only conjectured complete). For extended formulations, Fiorini (2004) introduced the Boolean-lattice network-flow formulation for the multiple-choice polytope, and Davis-Stober, Doignon, Fiorini, Glineur, and Regenwetter (`arXiv:1710.02679`, Sec. 5.1) explicitly give the $n 2^{n-1}$-arc network-flow extended formulation for the linear ordering polytope. On the complexity side, membership in $P_n$ lies in $\mathsf{NP}$ (by Carathéodory's theorem on $0/1$ vertices) and is $\mathsf{NP}$-hard via linear ordering / Minimum Feedback Arc Set (*Pairwise Calibrated Rewards for Pluralistic Alignment*, `arXiv:2506.06298`, NeurIPS 2025, Sec. 3 & App. D.1; Chang, Saito, and Zhu, *Alternative Computational Formulations for Testing Discrete-Choice Random Utility Models: Half-Space and Network-Flow Formulations*, `arXiv:2611.19177`, Nov 2026, Prop. 1 & Sec. A.5.1). Totschnig, Vasishta, and Vetta study the poset-width relaxation (rationality number), leaving the complete facet characterization of $P_n$ open. arXiv and web searches in December 2026 found no complete facet characterization for $n \ge 8$ or general $n$.

## Sources

- [Matrix Rationalization via Partial Orders (arXiv:2405.20976, SAGT 2024)](https://arxiv.org/abs/2405.20976)
- [Pairwise Calibrated Rewards for Pluralistic Alignment (arXiv:2506.06298, NeurIPS 2025)](https://arxiv.org/abs/2506.06298)
- [Alternative Computational Formulations for Testing Discrete-Choice Random Utility Models: Half-Space and Network-Flow Formulations (arXiv:2611.19177, Nov 2026)](https://arxiv.org/abs/2611.19177)
- [Extended Formulations for Order Polytopes through Network Flows (arXiv:1710.02679, 2017)](https://arxiv.org/abs/1710.02679)
- [SMAPO — Library of Small 0/1-Polytopes (LOP(6)–LOP(8), MathBases entry)](https://mathbases.org/d/smapo)
