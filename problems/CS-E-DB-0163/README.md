# Complexity Classification for Counting Conjunctive Queries of Unbounded Arity

## Question

For a class $\mathcal{C}$ of relational conjunctive queries $(A, S)$ (where $A$ is the relational structure of atoms and $S \subseteq A$ is the set of free variables), the counting problem $\#\mathrm{CQ}[\mathcal{C}]$ asks, given a query $(A, S) \in \mathcal{C}$ and a finite relational structure $\mathbf{B}$, to compute $|\mathrm{hom}(A, \mathbf{B}, S)|$, the number of assignments to $S$ extending to a homomorphism $A \to \mathbf{B}$.

Chen and Mengel (`LIPIcs.ICDT.2015.110` / `arXiv:1408.0890v3`) established a complete parameterized/classical trichotomy for every recursively enumerable class $\mathcal{C}$ of **bounded arity**: $\#\mathrm{CQ}[\mathcal{C}]$ is either polynomial-time tractable (when both the $\#$-cores of $\mathcal{C}$ and $\mathrm{contract}(\mathcal{C})$ have bounded treewidth), interreducible with $\mathrm{Clique}$ / $\mathsf{W}[1]$-hard, or at least as hard as $\#\mathrm{Clique}$ / $\#\mathsf{W}[1]$-hard. What is the corresponding complexity classification for $\#\mathrm{CQ}[\mathcal{C}]$ on classes of conjunctive queries of **unbounded arity**?

**Open Problem (`LIPIcs.ICDT.2015.110` / `arXiv:1408.0890v3`, Section 8 "Conclusion"):** *"While this solves the bounded arity case completely, the most apparent open question is what happens for the unbounded arity case."*

## Known

- For the *decision* problem $\mathrm{CQ}[\mathcal{C}]$ ($S = \emptyset$) on unbounded-arity structures, Marx (`JACM 2013`) characterized fixed-parameter tractability (assuming ETH) in terms of bounded **submodular width** of cores of hypergraphs in $\mathcal{C}$. Even for quantifier-free counting ($\#\mathrm{Hom}$), it remains open in full generality whether Marx's submodular-width characterization adapts directly to exact counting.
- For unions of conjunctive queries of bounded arity, Chen and Mengel (`PODS 2016`) and subsequent work (`arXiv:2311.10634v3`) extended the trichotomy and studied the meta-complexity of linear-time counting; Dell, Roth, and Wellnitz (`arXiv:2103.12468v3`) analyzed approximate counting complexity.
- Recent progress in November 2026 (`arXiv:2609.21840v1`) resolves the $\mathsf{FPT} = \mathsf{PTIME}$ equivalence for unbounded-arity exact homomorphism counting $\#\mathrm{Hom}(\mathcal{H})$ on hypergraph classes $\mathcal{H}$ of bounded incidence degeneracy or bounded primal independence number (bounding fractional hypertree width via adaptive width), while the general classification of unbounded-arity $\#\mathrm{CQ}[\mathcal{C}]$ (even for arbitrary quantifier-free $\#\mathrm{Hom}$ and with existentially quantified variables) remains open.

In the primary source ([arXiv:1408.0890](https://arxiv.org/abs/1408.0890)), the authors state verbatim: "In this article, we study the fundamental problem of counting, given a conjunctive query and a relational database, the number of answers to the query on the database."

## Sources

- Hubie Chen and Stefan Mengel, "A Trichotomy in the Complexity of Counting Answers to Conjunctive Queries", *18th International Conference on Database Theory (ICDT 2015)*, LIPIcs Vol. 31, pp. 110–126, [doi:10.4230/LIPIcs.ICDT.2015.110](https://doi.org/10.4230/LIPIcs.ICDT.2015.110); extended version [arXiv:1408.0890v3](https://arxiv.org/abs/1408.0890), Section 8.
- Recent partial progress (bounded incidence degeneracy / primal independence): [arXiv:2609.21840v1](https://arxiv.org/abs/2609.21840), Nov 2026.
