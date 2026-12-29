# Effective Computation of Immersion Obstruction Sets from MSO2 Descriptions

## Question

Let $\le_{\mathrm{im}}$ denote the graph immersion ordering: a finite multigraph $H$ is *immersed* in a finite multigraph $G$ ($H \le_{\mathrm{im}} G$) if there is an injective vertex map $\varphi : V(H) \to V(G)$ together with pairwise edge-disjoint walks in $G$ connecting $\varphi(u)$ to $\varphi(v)$ for each edge $e = \{u, v\} \in E(H)$. By Robertson and Seymour's proof of Nash-Williams' immersion conjecture (*Graph Minors XXIII*, 2010), every immersion-closed class $\mathcal{C}$ of finite graphs is characterized by a finite minimal forbidden immersion obstruction set $\mathbf{obs}_{\le_{\mathrm{im}}}(\mathcal{C})$.

Consider graph classes $\mathcal{C}$ defined by sentences $\varphi$ in Monadic Second-Order Logic over the incidence signature $\tau_{\mathcal{G}} = \{V, E, I\}$ ($\mathrm{MSO}_2$, permitting quantification over vertices, edges, vertex sets, and edge sets). Does there exist a halting Turing machine that, given solely an $\mathrm{MSO}_2$ sentence $\varphi$ defining an immersion-closed graph class $\mathcal{C}(\varphi)$, outputs the finite minimal immersion obstruction set $\mathbf{obs}_{\le_{\mathrm{im}}}(\mathcal{C}(\varphi))$?

## Known

For minor-closed graph classes, Fellows and Langston (1994) showed that computing the minor obstruction set from a Turing-machine membership decider is recursively unsolvable (an implication extending equally to the immersion ordering), and Courcelle, Downey, and Fellows (*J. UCS* 3(11), 1997) proved further that the minor obstruction set cannot be computed uniformly from an $\mathrm{MSO}$ description of a minor-closed class.

In *Effective Computation of Immersion Obstructions for Unions of Graph Classes* (`arXiv:1207.5636`, SWAT 2012 / *J. Comput. System Sci.* 2014), Archontia C. Giannopoulou, Iosif Salem, and Dimitris Zoros adapt the Adler–Grohe–Kreutzer machinery to the immersion ordering, showing that $\mathbf{obs}_{\le_{\mathrm{im}}}(\mathcal{C})$ is computable when given both an $\mathrm{MSO}_2$ description and an explicit treewidth bound on minimal obstructions, and proving computability for finite unions $\mathcal{C}_1 \cup \mathcal{C}_2$ of immersion-closed classes whose obstruction sets are known. In Section 5 (*Conclusions and further work*), they pose the general $\mathrm{MSO}_2$ question: *"Finally, it was proven by B. Courcelle, R. Downey and M. Fellows [10] that the obstruction set of a minor-closed graph class $\mathcal{C}$ cannot be computed by an algorithm whose input is a description of $\mathcal{C}$ as an MSO-sentence. The computability of the obstruction set of an immersion-closed graph class $\mathcal{C}$, given solely an MSO description of $\mathcal{C}$, remains an open problem."*

## Lean statement

Re-formalized constructively in [`TC1108.lean`](../../Boundless/Problems/Curated/TC1108.lean) as [`DriveCurated.Batch212.TC1108.MSOImmersionObstructionComputable`](../../Boundless/Problems/Curated/TC1108.lean) (replacing the batch submission's non-uniform TM-decider formulation and broken path-endpoint `IsImmersedIn`). Defines finite multigraphs `Multigraph`, proper edge-disjoint-walk immersion `IsImmersedIn` (injective vertex map plus nonempty trail map with pairwise disjoint edge sets), typed de Bruijn $\mathrm{MSO}_2$ syntax `MSO2Formula` and incidence-structure semantics `evalMSO2`, prefix-free encodings `encodeMSO2` and `encodeMultigraphList`, minimal obstruction bases `IsMinimalImmersionObstructionSet`, and uniform halting Turing-machine computation `runTM`, along with proved sanity theorems (`isImmersedIn_refl`, `k2_not_immersedIn_e2`, and `allGraphsSentence_closed_and_obs`).

## Sources

- [Effective Computation of Immersion Obstruction Sets for Unions of Graph Classes (Giannopoulou, Salem, and Zoros, 2012/2014)](https://arxiv.org/abs/1207.5636)
