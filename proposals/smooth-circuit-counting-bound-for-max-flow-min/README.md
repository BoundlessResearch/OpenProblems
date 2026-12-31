# Smooth Circuit Counting Bound for Max-Flow Min-Cut Matroids

## Question

A binary matroid $M = (E, \mathcal{I})$ is a **max-flow min-cut (MFMC) matroid** (Seymour 1977) if for every distinguished element $e_0 \in E$ and every nonnegative integer capacity function $w : E \setminus \{e_0\} \to \mathbb{Z}_{\ge 0}$, the maximum number of circuits containing $e_0$ that can be packed without using any $e \neq e_0$ more than $w(e)$ times equals the minimum $w$-weight of a cocircuit containing $e_0$ (equivalently, binary matroids with no $F_7^*$ minor). Every graphic, cographic, and regular matroid is an MFMC matroid.

**Open Problem (Conjecture 8 of Khanna, Putterman, and Song, ICALP 2026):** Let $M = (E, \mathcal{I})$ be a max-flow min-cut matroid on $m = |E|$ elements with minimum circuit length $\ell$. Does there exist a universal constant $c > 0$ such that for every positive integer $\alpha \in \mathbb{Z}_+$, $M$ has at most $m^{c \alpha}$ circuits of length at most $\alpha \cdot \ell$?

## Known

From the source abstract (arXiv:2511.04826):

> "We study the parallel complexity of finding a basis of a graphic matroid under independence-oracle access."


- **Graphic and cographic matroids:** For graphic matroids (where circuits are simple cycles), classical cycle-counting bounds give at most $(2m)^{2\alpha}$ cycles of length at most $\alpha \cdot \ell$. For cographic matroids (where circuits are minimal cuts), Karger's cut-counting theorem gives at most $m^{2\alpha}$ cuts of size at most $\alpha \cdot \ell$.
- **Algorithmic consequence (Khanna, Putterman, and Song, ICALP 2026):** The authors introduce a cycle-isolation framework that yields an optimal $O(\log m)$-round, $\mathrm{poly}(m)$-query parallel independence-oracle basis-finding algorithm for any binary matroid satisfying the smooth circuit counting bound $m^{O(\alpha)}$. Thus, proving Conjecture 8 would immediately imply an optimal $O(\log m)$-round, $\mathrm{poly}(m)$-query parallel basis-finding algorithm for all MFMC matroids, and proving it even for the subclass of **regular matroids** would yield the same optimal algorithm for all regular matroids.
- **Prior circuit-counting bounds:** Weaker circuit-counting bounds for regular and MFMC matroids are known in the literature (e.g., for minimum or near-minimum circuits), but strengthening them to the smooth $m^{O(\alpha)}$ bound across all $\alpha \in \mathbb{Z}_+$ remains open.

## Sources

- Sanjeev Khanna, Aaron Putterman, and Junkai Song, *"Optimal Parallel Basis Finding in Graphic and Related Matroids"*, 53rd International Colloquium on Automata, Languages, and Programming (ICALP 2026), LIPIcs Vol. 374, Article 125, pp. 125:1–125:22 (Conjecture 8). [https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.125/LIPIcs.ICALP.2026.125.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.125/LIPIcs.ICALP.2026.125.pdf)
- Sanjeev Khanna, Aaron Putterman, and Junkai Song, *"Optimal Parallel Basis Finding in Graphic and Related Matroids"*, `arXiv:2511.04826v1` [cs.DS], November 6, 2025. [https://arxiv.org/abs/2511.04826](https://arxiv.org/abs/2511.04826)
