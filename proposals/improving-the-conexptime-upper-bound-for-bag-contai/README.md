# Improving the coNExpTime Upper Bound for Bag Containment of Join-On-Free Conjunctive Queries

## Question

Under bag (multiset) semantics, a conjunctive query $Q_1$ is *bag-contained* in a conjunctive query $Q_2$ (written $Q_1 \sqsubseteq_{\mathrm{bag}} Q_2$) if for every database instance $D$ and every output tuple $t$, the multiplicity of $t$ in $Q_1(D)$ is at most its multiplicity in $Q_2(D)$. A conjunctive query is **join-on-free** (JoFQ) if its join variables are all free (distinguished) variables.

Konstantinidis and Mogavero (ICDT 2025) proved that deciding $Q_1 \sqsubseteq_{\mathrm{bag}} Q_2$ when $Q_1$ is join-on-free and $Q_2$ is an arbitrary conjunctive query is decidable in $\mathrm{coNExpTime}$. Can this $\mathrm{coNExpTime}$ upper bound be improved (e.g., to $\Pi_2^p$, $\mathrm{PSPACE}$, or $\mathrm{ExpTime}$), or is the problem $\mathrm{coNExpTime}$-complete?

## Known

- Bag containment of general conjunctive queries is a famous long-standing open problem in database theory (decidability itself is open, while the best-known lower bound is $\Pi_2^p$-hardness).
- Konstantinidis and Mogavero (ICDT 2025) proved decidability in $\mathrm{coNExpTime}$ for $Q_1 \sqsubseteq_{\mathrm{bag}} Q_2$ whenever $Q_1$ is a join-on-free query and $Q_2$ is an arbitrary conjunctive query.
- In Section 6 (p. 5:16) they state: *"Second, the potential to improve the CoNExpTime upper-bound of our algorithm remains uncertain. Achieving decidability within this complexity class is already a significant tour de force, but it is not yet clear whether the current approach includes redundancies that could be removed to yield a more efficient algorithm."*
- A September 2026 follow-up by Konstantinidis, Li, and Mogavero (arXiv:2609.30956) extends decidability to join-uniform queries while confirming that the upper bound for JoFQ-into-CQ bag containment remains $\mathrm{coNExpTime}$.

## Sources

- George Konstantinidis and Fabio Mogavero, *Bag Containment of Join-On-Free Queries*, ICDT 2025, LIPIcs Vol. 328, Article 5, pp. 5:1–5:20 ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol328-icdt2025/LIPIcs.ICDT.2025.5/LIPIcs.ICDT.2025.5.pdf)).
- George Konstantinidis, Jianing Li, and Fabio Mogavero, *Attacking Diophantus: Special Cases of Bag Containment*, arXiv:2609.30956v1, September 2026 ([arXiv](https://arxiv.org/abs/2609.30956)).
