# Does a relation-algebra reduct fail the finite representation property exactly when its signature contains composition with negation, or composition with meet?

## Question

In the relation-algebra signature $\{0,1,1',-,\cdot,+,;,{}^\smile\}$ a reduct is a sublanguage obtained by keeping some subset of the operations. A finite algebra over a reduct signature is representable if it is isomorphic to a concrete algebra of binary relations on some base set, with each operation interpreted in the usual way (composition as relational composition, converse as relational converse, the identity constant as equality, meet and join as intersection and union, negation as complement, $0$ and $1$ as the empty and universal relations). The reduct has the finite representation property (FRP) if every representable finite algebra is representable on a finite base set. Is it true that a reduct fails the FRP if and only if its signature contains both composition and negation, or both composition and meet?

## Known

Jaš Šemrl ("Finite Representation Property for Relation Algebra Reducts", arXiv:2111.01213, November 2021) conjectures that a relation-algebra reduct fails the finite representation property if and only if its signature contains both composition and negation, or both composition and meet. He proves the right-to-left implication (when composition appears together with negation, or together with meet, the FRP fails), building on Neuzerling\'s earlier results, and gives only preliminary evidence for the left-to-right implication. The conjecture refines a question of Hirsch on which reduct signatures have the finite representation property. Šemrl\'s UCL doctoral thesis ("Domain range semigroups and finite representations", 2023) revisits the conjecture and still proves only the negative (right-to-left) direction, leaving the positive direction open. Subsequent work by Hirsch, Jackson, and Šemrl (2025, Semigroup Forum / arXiv:2410.15906) establishes negative (UDR/UDFR) results on $\{-,;\}$ and $\{K_L,K_R,;\}$. Note that the accompanying Lean 4 formalization uses standard square representations on $U\times U$. arXiv and web searches in December 2026 found no resolution of the left-to-right direction.

## Sources

- [Finite Representation Property for Relation Algebra Reducts](https://arxiv.org/abs/2111.01213)
