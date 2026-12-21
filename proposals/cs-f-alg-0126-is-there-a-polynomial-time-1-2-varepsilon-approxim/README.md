# Is there a polynomial-time $(1/2+\varepsilon)$-approximation for Maximum Acyclic Subgraph?

## Question

In the Maximum Acyclic Subgraph (MAS) problem one is given a simple directed graph $G$ on $n$ vertices (no self-loops; antiparallel edges permitted) and seeks an acyclic spanning subgraph $H\subseteq G$ maximizing the number of edges $|E(H)|$ (equivalently a linear vertex ordering maximizing forward edges). Taking the better of an arbitrary ordering and its reverse gives $\ge|E|/2\ge\mathrm{OPT}/2$ edges, a $1/2$-approximation. Is there a constant $\varepsilon>0$ and a polynomial-time algorithm that always outputs an acyclic subgraph with $\ge(1/2+\varepsilon)\,\mathrm{OPT}$ edges? (The Lean formalization specifies a uniform deterministic Word-RAM algorithm.)

## Known

Cvetković and Protasov ("Maximal acyclic subgraphs and closest stable matrices", arXiv:1912.03783v2, 2020, p. 2) write: “It is not known if efficient algorithms exist to obtain an approximate solution with a factor $\delta>1/2$, and most likely the answer is negative [18].” Berger and Shor (SODA 1990) gave a polynomial-time $(1/2+\Omega(1/\sqrt{\Delta}))$-approximation for 2-cycle-free digraphs (vanishing as the maximum degree $\Delta\to\infty$; note `SimpleDigraph` in `Statement.lean` permits antiparallel edges); Charikar, Makarychev, and Makarychev (FOCS 2007) obtain $(1/2+\Omega(\delta/\log n))|E|$ edges when $\mathrm{OPT}\ge(1/2+\delta)|E|$. Unconditional $\mathsf{NP}$-hardness of approximation was proved beyond $65/66$ (Newman 2000), $14/15+\varepsilon$ (Austrin, Manokaran, and Wenner, *Theory of Computing* 2015, arXiv:1307.5090), and $2/3+\varepsilon$ (Bhangale and Khot, CCC 2019 / *Theory of Computing* 2022). Guruswami, Manokaran, and Raghavendra (FOCS 2008) and Guruswami, Håstad, Manokaran, Raghavendra, and Charikar (*SIAM J. Comput.* 2011) proved that beating $1/2$ is Unique-Games-hard.

As of December 2026, no polynomial-time $(1/2+\varepsilon)$-approximation is known, and unconditional inapproximability remains open; note that OpenAI's October 2026 unrefereed preprint *"The Unique Games Theorem"* (`openai/math`, family 102) and Dana Moshkovitz's ECCC TR26-353 (29 November 2026), if verified, would convert UGC-hardness to $\mathsf{NP}$-hardness (still conditional on $\mathsf{P}\neq\mathsf{NP}$). The complement problem, constant-factor approximation of minimum feedback arc set, is CS-F-ALG-0111; CS-F-GRPH-0191 (acyclic-subgraph chromatic number) differs. The Lean statement uses a deterministic Word-RAM model with masked arithmetic and $2^w\ge n^4$ addresses.

## Sources

- [Maximal acyclic subgraphs and closest stable matrices](https://arxiv.org/abs/1912.03783)
- [Austrin, Manokaran & Wenner, Theory of Computing 2015](https://arxiv.org/abs/1307.5090)
