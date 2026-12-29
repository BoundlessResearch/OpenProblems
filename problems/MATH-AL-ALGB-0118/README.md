# Polynomial Defining Equations and Zariski Closedness of Orthogonal Tensor Network Decompositions

## Question

Let $G$ be a tensor network graph whose vertices correspond to real orthogonally decomposable (odeco) tensors—either general odeco tensors or symmetric odeco tensors, as specified by the network model—with fixed bond dimensions (orthogonal decomposition ranks) on internal edges and $d$ dangling (uncontracted) edges of dimensions $n_1, \dots, n_d$, so that contracting along the internal edges produces a tensor in $\mathbb{R}^{n_1 \times \cdots \times n_d}$.

For a given orthogonal tensor network diagram $G$ (with fixed edge dimensions and symmetry type):
1. What are the polynomial equations generating the vanishing ideal of the Zariski closure (over $\mathbb{R}$ or $\mathbb{C}$) of the set of real tensors admitting such an orthogonal tensor network decomposition?
2. Is the real locus of orthogonally tensor-network-decomposable tensors itself Zariski closed in $\mathbb{R}^{n_1 \times \cdots \times n_d}$ (i.e., cut out purely by polynomial equations rather than requiring additional semialgebraic inequalities)?

## Known

- Real orthogonally decomposable (odeco) tensors of fixed format form a real algebraic variety cut out explicitly by quadratic polynomial equations expressing symmetric commutation of slice contractions (Robeva, *SIAM J. Matrix Anal. Appl.* 2016, `arXiv:1409.6685`; Boralevi, Draisma, Horobeț, and Robeva, *Israel J. Math.* 2017, `arXiv:1512.08031`; Robeva and Seigal, *Linear and Multilinear Algebra* 2017, `arXiv:1609.02607`).
- In *Orthogonal Decomposition of Tensor Trains* (*Linear and Multilinear Algebra* 70(21):6609–6639, 2022, DOI `10.1080/03081087.2021.1965947` / `arXiv:2010.04202v2`, Section 8, Problem 10), Halaseh, Muller, and Robeva extend odeco decompositions to contractions along trees and graphs of odeco $3$-tensors—including orthogonal and symmetric-orthogonal tensor trains—and ask verbatim (`Problem 10`): *"Find the polynomial equations that define the set of tensors that decompose according to a given orthogonal tensor network. Is the set of such tensors Zariski closed?"*
- Partial progress was obtained by Semnani and Robeva (*The Set of Orthogonal Tensor Trains*, *Vietnam Journal of Mathematics*, 2022 / `arXiv:2110.15479v1`), who determined the prime ideal of defining polynomial equations for the Zariski closure of symmetric orthogonal tensor trains of length $2$ and dimension $2$ ($\mathcal{SOT}_{2,2}$) and formulated a conjectural prime ideal for **length $2$ and arbitrary dimension $n$** ($\mathcal{SOT}_{2,n}$), explicitly noting they could not handle length $\ell > 2$. Even for tensor trains, both the defining equations for length $\ell > 2$ (or general network graphs) and whether the real locus itself is Zariski closed remain open.

## Sources

- Karim Halaseh, Tommi Muller, and Elina Robeva (2022), *Orthogonal Decomposition of Tensor Trains*, *Linear and Multilinear Algebra* 70(21):6609–6639 ([DOI:10.1080/03081087.2021.1965947](https://doi.org/10.1080/03081087.2021.1965947), [arXiv:2010.04202v2](https://arxiv.org/abs/2010.04202)), Section 8, Problem 10.
- Pardis Semnani and Elina Robeva (2022), *The Set of Orthogonal Tensor Trains*, *Vietnam Journal of Mathematics* ([arXiv:2110.15479v1](https://arxiv.org/abs/2110.15479)).
- Ada Boralevi, Jan Draisma, Emil Horobeț, and Elina Robeva (2017), *Orthogonal and unitary tensor decomposition from an algebraic perspective*, *Israel Journal of Mathematics* ([arXiv:1512.08031](https://arxiv.org/abs/1512.08031)).
- Elina Robeva (2016), *Orthogonal decomposition of symmetric tensors*, *SIAM J. Matrix Anal. Appl.* ([arXiv:1409.6685](https://arxiv.org/abs/1409.6685)).
- Elina Robeva and Anna Seigal (2017), *Singular vectors of orthogonally decomposable tensors*, *Linear and Multilinear Algebra* ([arXiv:1609.02607](https://arxiv.org/abs/1609.02607)).
