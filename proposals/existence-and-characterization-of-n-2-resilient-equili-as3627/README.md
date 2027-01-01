# Existence and Characterization of (n-2)-Resilient Equilibrium Protocols for Multi-Valued Distributed Consensus

## Question

Consider $n$ rational agents in a synchronous or asynchronous distributed network running a consensus protocol where each agent receives a private input from a finite domain $V$ with $|V| \ge 3$ (multi-valued consensus) and prefers that the common decided output equal its own input. A protocol forms a $k$-resilient equilibrium if no coalition of at most $k$ colluding agents can strictly increase its expected utility by deviating from the protocol. Afek, Harel, Jacob-Fanani, and Sulamy (arXiv:1909.03432v1) prove that an $(n-1)$-resilient equilibrium exists only for binary consensus ($|V| = 2$) with odd $n$ and uniform input/output distributions, and show that $(n-2)$-resilient equilibrium for binary consensus is achievable for every $n$. Determine for which values of $n$ and domain sizes $|V| \ge 3$ an $(n-2)$-resilient equilibrium protocol exists for multi-valued distributed consensus (under both synchronous and asynchronous communication models), and establish necessary and sufficient conditions on the input distribution and communication primitives.

## Known

Game-theoretic distributed consensus bridges Byzantine fault tolerance and mechanism design by analyzing when rational coalitions have no incentive to bias agreement outcomes. Afek et al. (arXiv:1909.03432v1) established a sharp separation between binary and multi-valued consensus at $(n-1)$-resilience and resolved binary $(n-2)$-resilience for all $n$, leaving the $(n-2)$-resilient multi-valued regime open.

As stated in the primary source: "The case of (n-2)-resilient equilibrium for \emph{multi-valued} consensus is left open."

## Sources

- [Consensus in Equilibrium: Can One Against All Decide Fairly? (arXiv:1909.03432)](https://arxiv.org/abs/1909.03432)
