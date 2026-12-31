# PSPACE-Completeness of Vertex Cover Reconfiguration on Graphs of Treewidth at Most Two

## Question

In the **Vertex Cover Reconfiguration** ($\mathrm{VCR}$) problem under the **Token Addition and Removal** ($\mathrm{TAR}$) model, we are given a finite simple undirected graph $G = (V, E)$, an integer capacity $k$, and two vertex covers $S, T \subseteq V$ of size at most $k$. The question asks whether there exists a sequence $S = C_0, C_1, \dots, C_\ell = T$ of vertex covers of $G$, each of size at most $k$, such that consecutive covers $C_i$ and $C_{i+1}$ differ in exactly one vertex ($|C_i \triangle C_{i+1}| = 1$).

While $\mathrm{VCR}$ is solvable in polynomial time on trees (treewidth $1$) and even-hole-free graphs, Wrochna (2018) proved that $\mathrm{VCR}$ is $\mathrm{PSPACE}$-complete on graphs of bounded treewidth (for some fixed constant treewidth $c$).

**Open Problem (`arXiv:1402.4926v3`, Section 1):** Is Vertex Cover Reconfiguration ($\mathrm{VCR}$) $\mathrm{PSPACE}$-complete already when restricted to graphs of **treewidth at most $2$** (or even outerplanar graphs)?

## Known

From the source abstract (arXiv:1402.4926):

> "Motivated by results establishing the W[1]-hardness of VCR when parameterized by $\ell$, we delineate the complexity of the problem restricted to various graph classes."


- Mouawad, Nishimura, Raman, and Siebertz (`arXiv:1402.4926v3`, Section 4) proved that $\mathrm{VCR}$ is solvable in polynomial time on trees, graphs with no even cycles (including odd-cycle cactus graphs), and restricted subclasses of cactus graphs (leaving unrestricted cactus graphs open—see `a related open problem`), and note that Wrochna (`2018`) proved $\mathrm{PSPACE}$-completeness on graphs of bounded pathwidth/treewidth for a fixed larger constant.
- On the related Independent Set Reconfiguration problem (equivalent to $\mathrm{VCR}$ under Token Jumping / Token Sliding up to complementation for $\mathrm{TJ}$/$\mathrm{TAR}$ variants), Abbas, Hamieh, Mouawad, and Slim (`arXiv:2611.20205`, Nov 15, 2026) proved $\mathrm{NP}$-hardness at **treewidth $4$** under both Token Sliding and Token Jumping, explicitly noting that the threshold at treewidth $2$ and $3$ (and $\mathrm{PSPACE}$-completeness of $\mathrm{VCR}$ at treewidth at most $2$) remains open.

## Sources

- Amer E. Mouawad, Naomi Nishimura, Venkatesh Raman, and Sebastian Siebertz, "Vertex Cover Reconfiguration and Beyond", *Algorithms* / ISAAC 2014, [arXiv:1402.4926v3](https://arxiv.org/abs/1402.4926), Dec 9, 2020, Sections 1 and 4.
- Hussein Abbas, Haydar Hamieh, Amer E. Mouawad, and Jad Slim, "Independent set reconfiguration is hard at treewidth four", [arXiv:2611.20205](https://arxiv.org/abs/2611.20205), Nov 15, 2026.
