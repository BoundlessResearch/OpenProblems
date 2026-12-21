# Sharp block-length bound $n(d)\ge(3d^2+1)/4$ and PR-code saturation for qubit permutation-invariant deletion codes

## Question

A permutation-invariant (PI) qubit code of block length $n$ is a code subspace of $(\mathbb{C}^2)^{\otimes n}$ that is invariant under every permutation of the $n$ qubits. Say such a code corrects up to $d-1$ deletion errors if, in the sense of the Knill--Laflamme error-correction conditions, the logical information can be recovered after the loss (deletion) of any $d-1$ of the $n$ physical qubits. Is it true that for every integer $d\ge2$ every qubit PI code correcting up to $d-1$ deletions has block length $$n\ge\frac{3d^2+1}{4}\qquad\Bigl(\text{equivalently }d\le\tfrac{\sqrt{12n-3}}{3}\Bigr),$$ and that this lower bound is sharp, being attained (saturated) by Pollatsek--Ruskai (PR) codes?

## Known

The conjecture is finding (i) of Bond, Minar, Ozols, Safavi-Naini and Visnevskyi (arXiv:2603.10981, March 2026), reached by an exhaustive numerical and constructive search for minimum-length qubit PI deletion codes; the paper states that the optimality of these constructions "remains an open problem". Ouyang showed that permutation-invariant codes of sufficient distance correct deletions because on PI codes deletions reduce to erasures, which underlies the deletion-correction model used here. Pollatsek and Ruskai introduced the PR code family. The only case rigorously settled is $d=2$ (single deletion): the exact minimum block length was determined analytically by the edge-colouring construction of arXiv:2605.22439 (Minimum-Length Permutation-Invariant Qudit Codes from Edge-Colorings of Complete Graphs). For every $d\ge3$ both the lower bound and the saturation claim rest only on numerics. Nearest site entries are the commuting local Hamiltonian problem (CS-F-QC-0055) and uniformly secure entanglement sharing (CS-F-QC-0058), both distinct; there is no other PI deletion-code entry on the site. Web and arXiv searches in December 2026 found no proof for general $d$.

## Sources

- [Permutation-invariant quantum codes for deletion errors (block-length bound and PR-code saturation)](https://arxiv.org/abs/2603.10981)
- [Minimum-Length Permutation-Invariant Qudit Codes from Edge-Colorings of Complete Graphs](https://arxiv.org/abs/2605.22439)
