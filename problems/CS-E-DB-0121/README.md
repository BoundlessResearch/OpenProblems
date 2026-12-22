# Can reachability in directed graphs be maintained with quantifier-free update formulas (DynProp) under single-edge deletions?

## Question

A DynProp program for single-edge deletions has finitely many auxiliary relations of fixed arities over the vertex set; after the deletion of an edge $(u,v)$, every auxiliary relation $R$ is replaced simultaneously by $\{\bar a:\varphi_R(\bar a,u,v)\}$, where $\varphi_R$ is a quantifier-free formula over equality, the edge relation $E$ and the auxiliary relations (evaluated in the structure before the change). Is there such a program and an initialisation of its auxiliary relations for every initial directed graph such that, after every finite sequence of single-edge deletions, a designated binary auxiliary relation equals the reachability relation of the current graph?

## Known

Schwentick, Vortmeier and Zeume (Sketches of Dynamic Complexity, SIGMOD Record 49(2), 2020) list as Open question 3: "Can reachability be maintained with quantifier-free update formulas under single-edge deletions?" They show (Thm 3.5) that Reach cannot be maintained with quantifier-free update rules and binary auxiliary relations, and state: "It is open whether Reach can be maintained with quantifier-free update rules under single edge modifications." So for quantifier-free rules even the case of insertions and deletions is open, with only binary auxiliary relations ruled out; Reach cannot be maintained without quantifiers under changes defined by quantifier-free formulas (Thm 3.6). Under insertions alone, storing the transitive closure gives a quantifier-free update; with first-order update formulas Reach is in DynFO under single-edge insertions and deletions (Datta, Kulkarni, Mukherjee, Schwentick and Zeume). The question does not fix how the auxiliary relations are initialised; the Lean statement allows any initialisation computed from the initial graph, the most permissive convention. arXiv and web searches (December 2026) found no answer. Related DynFO entries on the site: CS-E-DB-0002, CS-E-DB-0020, CS-E-DB-0021, CS-E-DB-0022, CS-E-DB-0088, CS-D-LANG-0023.

## Sources

- [Sketches of Dynamic Complexity](https://informatik.rub.de/wp-content/uploads/Zeume/SchwentickVZ2020SigmodRecords.pdf)
