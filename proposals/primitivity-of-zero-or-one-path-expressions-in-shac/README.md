# Primitivity of Zero-or-One Path Expressions in SHACL with Counts Limited to One or Two

## Question

In the description-logic formalization of non-recursive SHACL (`LIPIcs.ICDT.2022.15`, Section 2), **path expressions** are built from property names $p$, inverses $p^-$, union $E_1 \cup E_2$, composition $E_1 / E_2$, Kleene star $E^*$, and zero-or-one paths $E?$ (denoting $E \cup \mathrm{id}$ over the infinite node universe $N$). **Shapes** are built from $\top$, constants $\{c\}$, Boolean connectives, qualified number restrictions $\ge_n E.\varphi$ ($n \ge 1$), equality tests $\mathrm{eq}(E, p)$, disjointness tests $\mathrm{disj}(E, p)$, and closure constraints $\mathrm{closed}(R)$. For a feature subset $F \subseteq \{\mathrm{eq}, \mathrm{disj}, \mathrm{closed}, ?\}$, let $\mathcal{L}(F)$ denote the class of shape schemas $\mathcal{S} = \{\varphi_1 \subseteq \varphi_2\}$ using only features from $F$.

Bogaerts, Jakubowski, and Van den Bussche (`LIPIcs.ICDT.2022.15`, Theorem 4) prove that every feature in $\{\mathrm{eq}, \mathrm{disj}, \mathrm{closed}, ?\}$ is primitive: for $X = ?$, the query $Q_?$—every node with an outgoing $r$-edge has at least three distinct non-self $r$-successors, expressed by $\exists r.\top \subseteq \ge_4 r?.\top$—cannot be expressed by any shape schema in $\mathcal{L}(F)$ with $? \notin F$. However, this separation uses the counting quantifier $\ge_4$, whereas SHACL schemas in practice commonly count only up to $1$ or $2$.

**Open Problem (`LIPIcs.ICDT.2022.15`, Section 5, p. 15):** Does the zero-or-one path operator `?` still add expressive power to non-recursive SHACL schemas (relative to $\mathrm{id}$-free syntax) when all counting quantifiers $\ge_n E.\varphi$ are restricted to $n \in \{1, 2\}$?

## Known

- **Arbitrary counts ($n \ge 4$):** For any feature set $F \subseteq \{\mathrm{eq}, \mathrm{disj}, \mathrm{closed}\}$ without explicit $\mathrm{id}$ in path expressions or node-shape $\mathrm{eq}(\mathrm{id}, p)/\mathrm{disj}(\mathrm{id}, p)$, $Q_? \in \mathcal{L}(\{?\}) \setminus \mathcal{L}(F)$ via $\exists r.\top \subseteq \ge_4 r?.\top$ (`LIPIcs.ICDT.2022.15`, Proposition 5 & Theorem 4).
- **Extended LMCS 2024 formulation:** In the journal version (`LMCS` 20(1):16, 2024 / `arXiv:2212.03553`, Section 2.1 Remark 2.3 & Section 3.1 Lemma 3.3), Bogaerts, Jakubowski, and Van den Bussche replace `?` in the primitive path grammar with explicit identity $\mathrm{id}$ (observing that node-shape $\mathrm{eq}(\mathrm{id}, p)$ and $\mathrm{disj}(\mathrm{id}, p)$ already exist in real SHACL while $E? \equiv E \cup \mathrm{id}$), leaving only the three primitive features $\{\mathrm{eq}, \mathrm{disj}, \mathrm{closed}\}$ when $\mathrm{id}$ is present and without resolving whether `?` without $\mathrm{id}$ remains primitive when counts are restricted to $n \in \{1, 2\}$.

In the primary source ([arXiv:2212.03553](https://arxiv.org/abs/2212.03553)), the authors state verbatim: "SHACL is a W3C-proposed schema language for expressing structural constraints on RDF graphs."

## Sources

- Bart Bogaerts, Maxime Jakubowski, and Jan Van den Bussche, "Expressiveness of SHACL Features", in *25th International Conference on Database Theory (ICDT 2022)*, LIPIcs Vol. 220, Article 15, pp. 15:1–15:16, Mar 2022, [LIPIcs.ICDT.2022.15](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICDT.2022.15), Sections 2, 3, and 5.
- Bart Bogaerts, Maxime Jakubowski, and Jan Van den Bussche, "Expressiveness of SHACL Features and Extensions for Full Equality and Disjointness Tests", *Logical Methods in Computer Science* 20(1):16, Feb 2024, [arXiv:2212.03553](https://arxiv.org/abs/2212.03553), Sections 2 and 3.
