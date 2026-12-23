# Can a one-pass streaming algorithm achieve approximation factor exactly 3 for monotone submodular matching?

## Question

The edges of a simple $n$-vertex graph arrive one at a time in adversarial order. A nonnegative monotone submodular $f$ on edge sets is accessible through a value oracle on sets of arrived edges, and all working storage, including query workspace, counts toward space. Is there a randomized one-pass algorithm using $O(n\,\mathrm{polylog}\,n)$ bits that outputs a matching $M$ with $\mathbb E[f(M)]\ge\mathrm{OPT}/3$ on every input, where $\mathrm{OPT}$ is the maximum of $f$ over matchings of the graph?

## Known

Hajiaghayi, Monemizadeh and Yang (The Complexity of Submodular Matching in One-Pass Streams, arXiv:2611.35129v1, November 2026) prove (Theorem 1.2) that for every fixed $R<3$ no randomized one-pass algorithm using $O(n\log^a n)$ words of $O(\log n)$ bits achieves $\mathbb E[f(M)]\ge\mathrm{OPT}/R$ on every simple bipartite graph, even with unrestricted computation and arbitrarily many value-oracle queries. They also give (Theorem 1.1) a randomized one-pass 4.525-approximation for general simple graphs with $O((\nu+1)\log^2 n)$ words. §1.1: \"Whether an algorithm can achieve a factor of exactly 3 remains open.\" §6: \"The lower bound permits a factor of exactly 3 and already applies on bipartite graphs. It remains open whether such a factor is attainable.\" Earlier one-pass algorithms achieved about 7.75 (Chakrabarti and Kale) and $4+2\sqrt3\approx7.46$ (Levin and Wajc). Re-checked in December 2026: arXiv searches (submodular matching in the title; submodular, matching and one-pass in the abstract) return only this paper and older work, a web search found nothing newer, and the OpenAI and Valency lists do not mention it. A supplied Lean statement was defective, because oracle queries could range over all arrived edges at no memory cost, which allowed an exact offline optimum. It was replaced by the statement described below.

## Sources

- [The Complexity of Submodular Matching in One-Pass Streams](https://arxiv.org/abs/2611.35129)
