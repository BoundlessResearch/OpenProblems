# Is there an integral 3/2-competitive algorithm for incremental vertex cover on forests?

## Question

In the incremental (offline, clairvoyant) model, the full forest ($m \ge 1$ edges, no self-loops, parallel edges, or cycles) and the arrival order of its edges $e_1,\dots,e_m$ are known a priori; a solution is a nested sequence of integral vertex covers $C_1\subseteq C_2\subseteq\dots\subseteq C_m$ with each $C_t$ covering the first $t$ edges ($t \in \{1,\dots,m\}$). Its competitive ratio is the worst-case ratio over prefix steps $t$ between $|C_t|$ and the **size of a** minimum vertex cover of the first $t$ edges. Is there such a sequence that is $3/2$-competitive at every step on every incremental forest? (`Statement.lean`'s `Goal` expresses the existence of such a monotone family, equivalent to clairvoyant algorithm existence without runtime constraints.)

## Known

Júlia Baligács, Bartłomiej Bosek, Yann Disser, Andreas Emil Feldmann, Grzegorz Gutowski, Katarzyna Kępińska, Paweł Putra, and Anna Zych-Pawlewicz ("Online and Incremental Fractional Vertex Cover on Trees", 34th Annual European Symposium on Algorithms, ESA 2026, LIPIcs Vol. 388, pp. 158:1–158:15, doi:10.4230/LIPIcs.ESA.2026.158; arXiv:2608.24630v1) write: *"It remains open what the competitive ratio of the integral version of the problem is. For this, we formulate the following conjecture, which we verified for all instances on at most 10 vertices via exhaustive search with a computer program."* They then state Conjecture 7: *"There exists an integral 3/2-competitive algorithm for incremental vertex cover on forests."*

Surrounding results in the same paper include **Theorem 6** (the half-integral `TwoChildRule` is $3/2$-competitive), **Theorem 9** (a matching $3/2$ lower bound for arbitrary fractional incremental algorithms on trees), and **Proposition 8** (a $5/3$ lower bound for integral algorithms on rooted trees whose decision on $(u, v)$ depends only on the subtree of ancestors/descendants and edge order). Recent 2026 papers—Bosek, Gutowski, Putra, and Zych-Pawlewicz ("Tight Competitive Bounds for Online Matching on Forests", arXiv:2611.12210, November 2026, giving tight $7/4$ for online fractional vertex cover on forests), Bienkowski (arXiv:2611.12237, November 2026, giving $4-\sqrt{5}\approx 1.764$), and Tang and Zhang (arXiv:2608.04994, August 2026, tight lower bound $2$ on general bipartite graphs under edge arrivals)—address the *online* (non-clairvoyant) fractional/randomized models and do not resolve Conjecture 7 as of December 2026.

## Sources

- [Online and Incremental Fractional Vertex Cover on Trees (arXiv:2608.24630)](https://arxiv.org/abs/2608.24630)
- [ESA 2026 Proceedings (LIPIcs Vol. 388, doi:10.4230/LIPIcs.ESA.2026.158)](https://doi.org/10.4230/LIPIcs.ESA.2026.158)
- [Bosek, Gutowski, Putra & Zych-Pawlewicz, arXiv:2611.12210](https://arxiv.org/abs/2611.12210)
- [Bienkowski, arXiv:2611.12237](https://arxiv.org/abs/2611.12237)
- [Tang & Zhang, arXiv:2608.04994](https://arxiv.org/abs/2608.04994)
