# Complexity of Deciding Local Optimality for Harmonious Broadcast Dependency Sets

## Question

Consider a full conjunctive query $Q$ without self-joins, $A_0 \leftarrow A_1, \dots, A_n$, evaluated over an asynchronously distributed database in a coordination-free manner via an **oblivious broadcasting function** (OBF) $f$, which maps each node's local instance $J$ to a subset of broadcast facts $f(J) \subseteq J$ independently of other nodes. An OBF $f$ is **correct** for $Q$ if $Q(I) = \bigcup_{c \in N} Q(H(c) \cup B(f, H))$ for every instance $I$ and distribution $H$, and **locally optimal** if no strictly smaller correct OBF $g \subsetneq f$ exists.

A **broadcast dependency set** (BDS) $S$ consists of pairs $(\tau, T)$ of partial atomic equality/inequality types over $Q$ (with pairwise disjoint key types and variable containment $\mathrm{Vars}(\tau') \subseteq_{\tau'} \mathrm{Vars}(\tau)$ for all $\tau' \in T$), inducing an OBF $f_S$ that keeps a fact $f$ static at a node iff its dependency facts for $(\tau, T) \in S$ are locally present. A BDS $S$ is **harmonious** if every two partial atomic types occurring anywhere in $S$ (keys or dependencies) are either extensionally equal or disjoint; an **open** BDS enforces no equality or inequality constraints ($\phi = (\emptyset, \emptyset)$).

**Open Problem (`LIPIcs.ICDT.2015.291`, Section 5.2, Theorem 16):** Given a full conjunctive query $Q$ without self-joins and a harmonious BDS $S$ for $Q$ whose induced OBF $f_S$ is correct for $Q$, is deciding whether $f_S$ is locally optimal $\mathrm{coNP}$-complete or solvable in polynomial time?

## Known

From the source abstract (https://doi.org/10.1007/s00224-016-9719-8):

> "In a distributed context where data is dispersed over many computing nodes, monotone queries can be evaluated in an eventually consistent and coordination-free manner through a simple but naive broadcasting strategy which makes all data available on every computing node."


- Ketsman and Neven (`LIPIcs.ICDT.2015.291`, Lemma 6) prove that no globally optimal OBF exists for any conjunctive query with at least two distinct body atoms, motivating local optimality, and prove that BDS is a sound and expressively complete representation for locally optimal OBFs (Theorem 18).
- Deciding whether $f_S$ is correct for $Q$ is $\mathrm{coNP}$-complete for general BDSs, and in $\mathrm{PTIME}$ when $S$ is harmonious (`LIPIcs.ICDT.2015.291`, Theorem 14).
- Deciding whether $f_S$ is locally optimal (given correctness) is in $\mathrm{coNP}$ for general BDSs and in $\mathrm{PTIME}$ when $S$ is open (`LIPIcs.ICDT.2015.291`, Theorem 16).
- By Lemma 15 (`LIPIcs.ICDT.2015.291`), local optimality for a correct BDS $S$ is equivalent to syntactic conditions (3a)–(3c); for harmonious BDSs, conditions (3a) and (3c) are verifiable in polynomial time, isolating condition (3b) as the remaining source of complexity.
- Neither the journal version (*Theory Comput. Syst.* 2017) nor subsequent work through 2026 resolves the $\mathrm{coNP}$-complete vs. $\mathrm{PTIME}$ status for harmonious BDSs.

## Sources

- Bas Ketsman and Frank Neven, "Optimal Broadcasting Strategies for Conjunctive Queries over Distributed Data", *18th International Conference on Database Theory (ICDT 2015)*, LIPIcs Vol. 31, pp. 291–307, [DOI:10.4230/LIPIcs.ICDT.2015.291](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICDT.2015.291), Sections 4–6.
- Bas Ketsman and Frank Neven, "Optimal Broadcasting Strategies for Conjunctive Queries over Distributed Data", *Theory of Computing Systems*, 61(1):233–260, 2017, [DOI:10.1007/s00224-016-9719-8](https://doi.org/10.1007/s00224-016-9719-8).
