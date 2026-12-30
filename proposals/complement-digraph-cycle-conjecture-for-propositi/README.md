# Complement-Digraph Cycle Conjecture for Propositional Gossip Protocols

## Question

Does every connected loopless directed graph $G$ whose complement digraph $\overline{G}$ (containing directed edge $(a, b)$ whenever $a \neq b$ and $(a, b) \notin E(G)$) contains a directed cycle fail to admit a correct distributed propositional gossip protocol?

Here a propositional gossip protocol assigns each agent $a$ a finite set of rules $\psi \to ab$ where $a \to b$ is a directed edge in $G$ and the guard $\psi \in \mathcal{L}_a$ is a Boolean combination of caller-local secret-familiarity atoms $F_a s$. A protocol is *correct* if it is partially correct (every terminal leaf of its computation tree makes every agent an expert knowing all secrets) and terminating (no infinite computation exists from the initial situation).

## Known

- Apt and Wojtczak (2019, Problem 5) ask for a characterization of the class of directed graphs admitting correct propositional gossip protocols.
- For complete graphs, the simple Learn New Secrets (`LNS`) protocol with rules $\neg F_i J \to ij$ is propositional and correct.
- For arbitrary connected digraphs, replacing $J$ by $\neg F_i J$ in `LNS` fails partial correctness (e.g., on paths of length $2$), whereas the natural protocol `Exp` using $\neg \mathrm{Exp}_i \to ij$ is partially correct but non-terminating (and need not terminate even under agent-fairness on $P_4$).
- Conversely, digraphs whose complement contains no directed cycles (such as tournaments or transitive DAGs with reverse-free complements) are natural candidates, while the authors conjecture that any directed cycle in the complement digraph precludes any correct propositional protocol.

In the primary source ([arXiv:1907.09097](https://arxiv.org/abs/1907.09097)), the authors state verbatim: "However, several, often deceptively simple, questions about this logic and the corresponding gossip protocols remain open."

## Sources

- Krzysztof R. Apt and Dominik Wojtczak (2019), *Open Problems in a Logic of Gossips* (TARK 2019, [arXiv:1907.09097v1](https://arxiv.org/abs/1907.09097)), Section 7, Problem 5.
