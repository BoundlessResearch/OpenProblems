# Canonical Graph Parameter Characterizing the Erdős–Pósa Property in Minor-Closed Classes

## Question

For a finite graph $H$, let $\mathcal{M}_H$ be the class of graphs containing $H$ as a minor. In any graph $G$, let $\operatorname{pack}_{\mathcal{M}_H}(G)$ denote the maximum number of pairwise vertex-disjoint subgraphs of $G$ containing $H$ as a minor, and let $\operatorname{cover}_{\mathcal{M}_H}(G)$ denote the minimum size of a vertex set $X \subseteq V(G)$ such that $G - X$ is $H$-minor-free. We say that $H$ has the *Erdős–Pósa property* in a graph class $\mathcal{G}$ if there exists a function $f : \mathbb{N} \to \mathbb{N}$ such that $\operatorname{cover}_{\mathcal{M}_H}(G) \le f(\operatorname{pack}_{\mathcal{M}_H}(G))$ for all $G \in \mathcal{G}$.

Does there exist, for every finite graph $H$, a minor-monotone graph parameter $\mathsf{EP}_H : \mathcal{G}_{\mathrm{all}} \to \mathbb{N}$ (necessarily unique up to asymptotic equivalence $p \sim q$, meaning each is bounded by a function of the other) such that for every minor-closed graph class $\mathcal{G}$, $H$ has the Erdős–Pósa property in $\mathcal{G}$ if and only if $\sup\{\mathsf{EP}_H(G) \mid G \in \mathcal{G}\} < \infty$?

## Known

Robertson and Seymour (*Graph Minors V*, 1986) proved that a graph $H$ has the Erdős–Pósa property in the class of all graphs if and only if $H$ is planar, whereas Liu (2022) confirmed Thomas's conjecture that every graph $H$ has the *half-integral* Erdős–Pósa property in all graphs (with a non-constructive proof).

In *Delineating Half-Integrality of the Erdős-Pósa Property for Minors: the Case of Surfaces* (arXiv:2406.16647v1, June 2024, Abstract & Section 1, Conjecture 1.1), Christophe Paul, Evangelos Protopapas, Dimitrios M. Thilikos, and Sebastian Wiederrecht conjecture that a canonical minor-monotone parameter $\mathsf{EP}_H$ exists for every $H$ characterizing all minor-closed classes where $H$ enjoys the integral Erdős–Pósa property: *"For every graph $H$ there exists a minor-monotone graph parameter $\mathsf{EP}_H$ such that $\mathcal{M}_H$ has the Erdős-Pósa property in a minor-closed graph class $\mathcal{G}$ if and only if $\mathsf{EP}_H$ is bounded in $\mathcal{G}$."* For planar $H$, $\mathsf{EP}_H \equiv 0$ works trivially. Paul et al. prove Conjecture 1.1 constructively for all antichains $\mathcal{Z} \in \mathcal{K} \cap \mathcal{V}$ of Kuratowski-connected shallow-vortex minors (including $K_5, K_{3,3}, K_{4,4}, K_6, K_7$, and the Petersen family, Theorem 1.2), identifying $\mathsf{EP}_{\mathcal{Z}}$ with the maximum Dyck-grid minor order over the minimal surfaces where $\mathcal{Z}$ embeds, and yielding parameterized approximation algorithms (Theorems 1.3–1.4). The full conjecture for arbitrary non-planar $H$ remains open.

## Lean statement

Re-formalized faithfully from the primary source in `FM559.lean` as `DriveCurated.Batch181.FM559.ErdosPosaCanonicalParameterConjecture` (replacing the free-field structure in the batch submission). Defines finite graphs `FinGraph`, connected induced vertex subsets `IsConnectedSubgraph`, minor models `HasMinorModelIn`, `IsMinor`, `HasMinorPacking`, `HasMinorCover`, `HasErdosPosaIn`, `IsMinorClosed`, `IsMinorMonotone`, and parameter equivalence `ParamEquiv`, together with five proved sanity theorems (`isMinor_refl`, `hasMinorPacking_zero`, `hasMinorCover_all`, `hasMinorPacking_le_cover`, and `ep_param_unique_up_to_equiv` proving uniqueness up to `ParamEquiv`). Formalized for Lean 4 / Mathlib `v4.36.0`.

## Sources

- [Delineating Half-Integrality of the Erdős-Pósa Property for Minors: the Case of Surfaces (Paul, Protopapas, Thilikos, and Wiederrecht, 2024)](https://arxiv.org/abs/2406.16647)
