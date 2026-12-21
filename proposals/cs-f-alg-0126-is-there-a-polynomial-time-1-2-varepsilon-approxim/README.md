# Is there a polynomial-time $(1/2+\varepsilon)$-approximation for Maximum Acyclic Subgraph?

## Question

In the Maximum Acyclic Subgraph (MAS) problem one is given a simple directed graph $G$ on $n$ vertices and seeks an acyclic spanning subgraph $H\subseteq G$ maximizing the number of edges $|E(H)|$ (equivalently a linear vertex ordering maximizing forward edges). Taking the better of an arbitrary ordering and its reverse gives $\ge|E|/2\ge\mathrm{OPT}/2$ edges, a $1/2$-approximation. Is there a constant $\varepsilon>0$ and a polynomial-time algorithm that always outputs an acyclic subgraph with $\ge(1/2+\varepsilon)\,\mathrm{OPT}$ edges?

## Known

Cvetković and Protasov (Maximal acyclic subgraphs and closest stable matrices, arXiv:1912.03783, 2020, p. 2) write: “It is not known if efficient algorithms exist to obtain an approximate solution with a factor $\delta>1/2$, and most likely the answer is negative.” Berger and Shor (STOC 1990) gave a polynomial-time $(1/2+\Omega(1/\sqrt{\Delta}))$-approximation (vanishing as the maximum degree $\Delta\to\infty$); Charikar, Makarychev and Makarychev (SODA 2007) obtain $(1/2+\Omega(\delta/\log n))|E|$ edges when $\mathrm{OPT}\ge(1/2+\delta)|E|$; Newman (2000) proved $\mathsf{NP}$-hardness beyond ratio $65/66$. Guruswami, Håstad, Manokaran, Raghavendra and Charikar (FOCS 2008 / SICOMP 2011) proved that beating $1/2$ is Unique-Games-hard. No unconditional polynomial-time $(1/2+\varepsilon)$-approximation is known (December 2026). The complement problem, constant-factor approximation of minimum feedback arc set, is CS-F-ALG-0111; CS-F-GRPH-0191 (acyclic-subgraph chromatic number) differs. The Lean statement uses a Word-RAM model with masked arithmetic and $2^w\ge n^4$ addresses.

## Sources

- [Maximal acyclic subgraphs and closest stable matrices](https://arxiv.org/abs/1912.03783)
