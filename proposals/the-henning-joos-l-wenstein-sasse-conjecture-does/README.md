# The Henning–Joos–Löwenstein–Sasse conjecture: does every cubic graph of order $n$ have an induced 2-regular set on at least $n/2$ vertices ($c_{\mathrm{ind}}(G)\ge n/2$)?

## Question

For a graph $G$, the induced cycles vertex number $c_{\mathrm{ind}}(G)$ is the maximum size of a vertex subset $S$ whose induced subgraph is 2-regular (every vertex of $S$ has exactly two neighbours inside $S$, so $G[S]$ is a disjoint union of induced cycles). Is it true that for every cubic (3-regular) simple graph $G$ of order $n$ there is such a set $S$ with $|S|\ge n/2$, equivalently $2|S|\ge n$?

## Known

From the source abstract (arXiv:2608.17851):

> "The induced cycles vertex number cind(G) is the largest size of a vertex set that induces a 2-regular subgraph of G."


Henning, Joos, Löwenstein and Sasse (Induced Cycles in Graphs, Graphs and Combinatorics 32 (2016) 2425–2441, arXiv:1406.0606) proved the general lower bound $c_{\mathrm{ind}}(G)\ge (n+2)/4$ for cubic graphs and the asymptotically sharp $c_{\mathrm{ind}}(G)>13n/20$ for claw-free cubic graphs, and raised the conjecture that $c_{\mathrm{ind}}(G)\ge n/2$ for all cubic $G$; the bound would be best possible in view of their extremal example. Knor, Sedlar and Škrekovski (Counterexamples to two conjectures on (1,2)-domination in cubic graphs, arXiv:2608.17851v2, '2026-08-19') disprove two unrelated Erves–Tepeh conjectures on $(1,2)$-domination, and explicitly state Conjecture 1 — 'If $G$ is a cubic graph of order $n$, then $c_{\mathrm{ind}}(G)\ge n/2$' — remains open: 'the gap between $(n+2)/4$ and $n/2$ remains open' and 'The original conjecture of Henning et al. is therefore untouched.' An NP-completeness result for a different Henning et al. quantity (arXiv:2610.26259) does not touch the $n/2$ bound. Searches of arXiv (title 'induced cycles vertex number'; 'c_ind' + cubic) and the web in December 2026 found no resolution. Related cubic/domination entries: CS-F-GRPH-0587 (uniquely restricted matchings in subcubic graphs) and CS-F-GRPH-0578 (the two-thirds locating-total-domination conjecture).

## Sources

- [Counterexamples to two conjectures on (1,2)-domination in cubic graphs](https://arxiv.org/abs/2608.17851)
- [Induced Cycles in Graphs](https://arxiv.org/abs/1406.0606)
