# Post-Quantum Public-Key Encryption from Tensor Isomorphism Without Commuting-Subgroup Linear Decomposition Attacks

## Question

Let $\mathbb{F}_q$ be a finite field and consider the group action of $\mathrm{GL}_{n_1}(\mathbb{F}_q) \times \mathrm{GL}_{n_2}(\mathbb{F}_q) \times \mathrm{GL}_{n_3}(\mathbb{F}_q)$ on the space of 3-tensors $\mathbb{F}_q^{n_1 \times n_2 \times n_3}$ underlying the Tensor Isomorphism (TI) problem, which is TI-complete and believed to resist quantum polynomial-time algorithms. While TI supports post-quantum digital signatures via zero-knowledge identification protocols, Chen and Wang (arXiv:2608.15030v1) show that Ko-Lee-style public-key encryption (PKE) instantiated with publicly generated commuting matrix subgroups is generically vulnerable to a polynomial-time linear decomposition attack in $d^3$-dimensional tensor space, leaving TI-based PKE open. Construct an IND-CPA-secure public-key encryption scheme (or key encapsulation mechanism) whose security reduces provably to the hardness of Tensor Isomorphism (or a structured TI variant without polynomial-time linear or algebraic structural attacks), or establish a rigorous black-box separation showing that TI-based group actions cannot yield secure PKE without additional algebraic trapdoor assumptions.

## Known

Diversifying post-quantum public-key encryption beyond lattice-based assumptions is a major priority in modern cryptography. Chen and Wang (arXiv:2608.15030v1) formalize and cryptanalyze commuting-subgroup tensor-action PKE constructions, explicitly confirming that secure public-key encryption from Tensor Isomorphism remains open.

As stated in the primary source: "Tensor isomorphism has been studied as an algebraic problem relevant to post-quantum cryptography, while its use in public-key encryption remains open."

## Sources

- [Tensor--Action Ko--Lee Cryptography: A Framework and Structural Cryptanalysis of Commuting Subgroup Constructions (arXiv:2608.15030)](https://arxiv.org/abs/2608.15030)
