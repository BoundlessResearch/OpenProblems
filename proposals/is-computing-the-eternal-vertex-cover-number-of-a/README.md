# Is computing the eternal vertex cover number of a Halin graph NP-hard?

## Question

In the eternal vertex cover game on a graph $G$, a set of guards occupies vertices forming a vertex cover; an attacker repeatedly attacks an edge, and in response every guard either stays or moves to a neighbour (the all-guards-move model), with at least one guard crossing the attacked edge, so that the guards again form a vertex cover. The eternal vertex cover number $\mathrm{evc}(G)$ is the least number of guards for which the defender can survive forever. A Halin graph is a planar graph obtained from a tree with no degree-two vertex and at least three leaves by adding a cycle through all its leaves in planar order. Is the decision problem $\{(G,k) : \mathrm{evc}(G)\le k\}$, restricted to Halin graphs $G$, NP-hard (equivalently, is computing $\mathrm{evc}(G)$ on Halin graphs NP-hard)?

## Known

Jasine Babu, Pratik Ghosal and Cipriyano Simoes ("Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155, v1 25 July 2026, v3 27 November 2026) give a linear-time algorithm producing an eternal vertex cover of a Halin graph $G$ with at most $\tfrac{3}{2}\,\mathrm{mvc}(G)$ guards, a $3/2$-approximation for $\mathrm{evc}(G)$, and show the ratio $\rho(\mathcal F)$ lies in $[\tfrac{7}{6},\tfrac{3}{2}]$ for Halin graphs, improving to a $4/3$ bound for caterpillar Halin graphs and several subclasses. They leave the exact complexity open, stating verbatim: "Whether computing eternal vertex cover number is NP-hard for Halin graphs remains an open problem, as is the case with treewidth two graphs." (Halin graphs have treewidth three.) Eternal vertex cover is NP-hard on general graphs and even on bipartite graphs of diameter six (where it admits no polynomial compression), while being polynomial on trees, cactus graphs and generalized trees; the series-parallel case is also open. arXiv (titles and abstracts for "eternal vertex cover" with "Halin", December 2026) and web searches found only the $3/2$ and $4/3$ approximations, with no NP-hardness proof or polynomial-time algorithm for Halin graphs. Distinct from existing graph entries such as CS-F-GRPH-0051 (Erdos packing problem) and the planar-drawing entries that mention Halin graphs (CS-I-VIS-0006, CS-I-VIS-0031), none of which concern eternal vertex cover.

## Sources

- [Eternal Vertex Cover Problem on Halin Graphs](https://arxiv.org/abs/2607.23155)
