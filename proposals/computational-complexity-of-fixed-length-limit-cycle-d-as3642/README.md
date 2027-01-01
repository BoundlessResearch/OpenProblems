# Computational Complexity of Fixed-Length Limit Cycle Detection in Non-Strongly-Connected Conjunctive Boolean Networks

## Question

A conjunctive Boolean network on $n$ vertices is defined by a directed interaction graph $G = (V, A)$ where each node $v \in V$ updates its Boolean state $x_v \in \{0, 1\}$ to the conjunction $\bigwedge_{u \in N^-(v)} x_u$ of its in-neighbors' states under a prescribed update schedule (parallel or block-sequential). For a fixed positive integer $k \ge 2$, the $k$-Limit-Cycle decision problem asks whether the conjunctive network defined by $G$ has a periodic attractor (limit cycle) of exact length $k$. Aracena, Bridoux, Gomez, and Salinas (arXiv:2203.11361v1) prove that when $k$ is given as part of the input the problem is $\mathrm{NP}$-complete, whereas when $G$ is strongly connected it is solvable in polynomial time ($\mathrm{P}$). Determine the exact computational complexity (membership in $\mathrm{P}$ versus $\mathrm{NP}$-completeness, or a dichotomy in $k$) of deciding whether a conjunctive Boolean network with a non-strongly-connected interaction digraph $G$ possesses a limit cycle of fixed constant length $k \ge 2$.

## Known

Conjunctive Boolean networks model monotone gene-regulatory circuits, asynchronous biological switches, and discrete automata dynamics. Determining whether fixed-period attractors can be detected in polynomial time on general non-strongly-connected interaction digraphs remains open since Aracena et al. (arXiv:2203.11361v1).

As stated in the primary source: "The case where k is a constant, but the interaction digraph is not strongly connected remains open."

## Sources

- [Complexity of limit cycles with block-sequential update schedules in conjunctive networks (arXiv:2203.11361)](https://arxiv.org/abs/2203.11361)
