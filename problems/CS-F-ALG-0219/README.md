# Polynomial-Time Solvability of Unrestricted Vertex Cover Reconfiguration on Cactus Graphs

## Question

In the Vertex Cover Reconfiguration ($\mathrm{VCR}$) problem, given a graph $G$, integers $k, \ell \ge 1$, and two vertex covers $S$ and $T$ of $G$ each of size at most $k$, the task is to decide whether $S$ can be transformed into $T$ by a sequence of at most $\ell$ single-vertex additions or removals such that every intermediate vertex set remains a vertex cover of $G$ of size at most $k$.

**Open Problem (`arXiv:1402.4926v3`, Conclusion):** Can the $\mathrm{VCR}$ problem be solved in polynomial time on cactus graphs without any restrictions on the size of $S$ and $T$?

## Known

From the source abstract (arXiv:1402.4926):

> "Motivated by results establishing the W[1]-hardness of VCR when parameterized by $\ell$, we delineate the complexity of the problem restricted to various graph classes."


- $\mathrm{VCR}$ is $\mathsf{PSPACE}$-complete on general graphs, remains $\mathsf{W}[1]$-hard parameterized by $\ell$ on bipartite graphs, and is $\mathsf{NP}$-hard yet fixed-parameter tractable on (regular) bounded-degree and nowhere dense graphs (Mouawad, Nishimura, Raman, and Siebertz, `arXiv:1402.4926v3`).
- Mouawad, Nishimura, Raman, and Siebertz proved that $\mathrm{VCR}$ is solvable in polynomial time on trees and on cactus graphs under additional restrictions on the sizes of $S$ and $T$.
- Without such size restrictions—for example, deciding in polynomial time whether a vertex cover of size $k - 1$ can be reconfigured to one of size $k - 2$ and finding a shortest reconfiguration sequence on cactus graphs—the complexity remains open.

## Sources

- Amer E. Mouawad, Naomi Nishimura, Venkatesh Raman, and Sebastian Siebertz, "Vertex Cover Reconfiguration and Beyond", [arXiv:1402.4926v3](https://arxiv.org/abs/1402.4926), Dec 2020 (v1 Feb 2014).
