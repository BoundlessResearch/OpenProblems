# General Semistandard Ballot Tableaux, Crystal Base Theory, and Local Coswitching Algorithms for All d-Complete Posets

## Question

Let $P$ be an arbitrary $d$-complete poset (constructed as a slant sum of Proctor's 15 slant-irreducible classes).
1. **General Semistandard and Ballot Tableaux**: Define a uniform, intrinsic notion of semistandard tableaux and ballot (highest weight) skew tableaux on every $d$-complete poset $P$ such that, for every skew shape $\lambda/\mu$ and rectification shape $\nu$, the ballot tableaux of shape $\lambda/\mu$ and content/type $\nu$ are in explicit bijection with the Haiman dual equivalence classes in $\mathcal{T}_{\lambda/\mu}$ of shape class $\nu$ (extending Corollary 2.21 and Propositions 6.3 and 6.11).
2. **Coplactic Crystal Operators and Local Coswitching**: Construct a coplactic crystal base structure (raising and lowering operators $E_{i}, F_{i}$ commuting with JDT slides whose highest weight elements coincide with the ballot tableaux above) and a general local algorithm computing $\mathrm{coswitch}_{P}(S, T)$ directly on pairs of ballot tableaux $(S, T)$ for all $d$-complete posets $P$, without resorting to global rectification and unrectification.

## Known

Proctor classified the $d$-complete posets as tree-like slant sums of 15 slant-irreducible poset classes corresponding to $\lambda$-minuscule elements of Weyl groups of simply laced Kac-Moody algebras, and proved that every $d$-complete poset $P$ has well-defined jeu de taquin (JDT) rectification. In `arXiv:2612.31246v1`, Brown and Gillespie extend Benkart-Sottile-Stroomer tableau switching and Haiman's dual equivalence to arbitrary posets (Theorems 2.10--2.11 and Proposition 2.19: within each shape class $\nu$ of skew labelings $\mathcal{T}_{\lambda/\mu}$, every JDT rectification class intersects every dual equivalence class in a unique labeling). On any poset $P$ with well-defined JDT, coswitching $\mathrm{coswitch}_{P}(S, T)$ is defined as conjugation of tableau switching by JDT rectification (Algorithm 2.26), which preserves both dual equivalence classes and rectification shapes and governs the monodromy and geometry of real Schubert curves in types $A$ and $B$.

To compute $\mathrm{coswitch}_{P}(S, T)$ locally without performing full JDT rectification and unrectification, one needs a canonical representation of dual equivalence classes by semistandard ballot (highest weight) tableaux and coplactic operators acting on them. Brown and Gillespie construct such ballot tableaux and prove local coswitching algorithms for four infinite slant-finite-dimensional families (Theorem 1.1):
- arbitrary rooted trees (Theorem 3.6);
- type $A^{k+}$ and $B^{k+}$ posets obtained by attaching a $k$-element tail below a type $A$ or $B$ poset (Theorem 4.3);
- bouquets formed by identifying the minima of multiple type $A^{k+}$ or $B^{k+}$ flowers at a common root (Theorem 5.6); and
- horizontal and vertical slant sums of two type $A$ posets for single-box coswitching (Theorems 6.6 and 6.12).

However, even a single slant sum of two type $A$ rectangles already requires delicate case splits and subscripted negative-entry conventions, and no general framework is known across all 15 slant-irreducible classes and arbitrary slant-sum trees.

Primary source open-problem quote: > "Besides generalizing coswitching itself, the algorithms necessitate the creation of a natural notion of semistandard and ballot tableaux for d-complete posets, which is an open problem in general."

## Sources

- [On extending (co)switching to $d$-complete posets (arXiv:2612.31246)](https://arxiv.org/abs/2612.31246)
