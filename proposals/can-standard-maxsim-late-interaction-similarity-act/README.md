# Can standard MaxSim late-interaction similarity act as a rank-equivalent evaluator of all CNF formulas?

## Question

For a query vector set $U$ and document vector set $V$ in $\mathbb{R}^d$, the standard MaxSim similarity is $S(U,V)=\sum_{u\in U}\max_{v\in V}\langle u,v\rangle$. Fix a number of Boolean variables $m\ge1$. Rank-equivalent evaluation of all CNFs asks for a finite dimension $d\ge1$, a document embedding $D$ sending each assignment $x\in\{0,1\}^m$ to a non-empty finite set of vectors in $\mathbb{R}^d$ of size polynomial in $m$, and a query embedding $Q$ sending each CNF formula $\varphi$ to a non-empty finite set of vectors of size polynomial in $m$ and the number of clauses, such that for every $\varphi$ and all assignments $x,y$ with $\varphi(x)=\text{true}$ and $\varphi(y)=\text{false}$ one has $S(Q(\varphi),D(x))>S(Q(\varphi),D(y))$. Does such a rank-equivalent standard-MaxSim evaluation exist for every $m$?

## Known

Killingback, Ingale, Zamani and Musco, "Quantifying and Expanding the Theoretical Capacity of Late-Interaction Retrieval Models" (arXiv:2607.05803, 7 Jul 2026), prove that standard MaxSim can act as a rank-equivalent evaluator for all positive (monotone) CNF formulas (Theorem 5.2), which helps explain late-interaction retrieval's advantage over single-vector inner products. Their Conclusion (Section 8) states: "Whether it is possible for standard MaxSim to act as a rank-equivalent evaluator of all CNFs remains an open question." The paper proposes a Signed MaxSim variant, but the open question quoted concerns *standard* MaxSim. This is a niche information-retrieval / machine-learning theory problem. No site entry covers MaxSim or late-interaction retrieval, and arXiv and web searches in December 2026 found no resolution.

## Sources

- [Quantifying and Expanding the Theoretical Capacity of Late-Interaction Retrieval Models](https://arxiv.org/abs/2607.05803)
