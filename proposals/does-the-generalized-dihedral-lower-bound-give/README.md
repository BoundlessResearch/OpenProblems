# Does the Generalized Dihedral Lower Bound Give the Exact Count of Reduced Pairwise Reflection-Symmetric Frequency Rectangles of Odd Order?

## Question

A frequency rectangle $A \in [n]^{2n \times n}$ belongs to $\mathsf{URS}(n, 2)$ if every row is a permutation of $[n]$, every symbol appears $2$ times in every column, and for all distinct columns $j_1 \neq j_2$ and distinct symbols $p \neq q$ one has pairwise reflection-symmetry:
$$|\{i : A_{i,j_1} = p,\; A_{i,j_2} = q\}| = |\{i : A_{i,j_1} = q,\; A_{i,j_2} = p\}|.$$
It is *reduced* ($\mathsf{URS}_{\mathrm{red}}(n, 2)$) if row $1$ is $(1, 2, \dots, n)$ and its rows are sorted non-decreasingly in lexicographical order.

Iurlano and Raidl (`arXiv:2606.28315v2`, Proposition 3 / equation (2)) proved that for every $n \ge 3$ not a power of $2$, every labeled abelian group structure $([n], +_A)$ with a fixed identity yields a distinct matrix $\mathsf{Mat}[\operatorname{Dih}(A)] \in \mathsf{URS}_{\mathrm{red}}(n, 2)$, establishing $|\mathsf{URS}_{\mathrm{red}}(n, 2)| \ge L(n)$ where $L(n)$ is the number of labeled abelian groups of order $n$ with a fixed identity (OEIS A058162).

For every **odd** $n \ge 3$, is this generalized dihedral lower bound exact, i.e., does $|\mathsf{URS}_{\mathrm{red}}(n, 2)| = L(n)$ always hold?

> "Generalized dihedral groups yield explicit constructions and a lower bound (2) on the number of solutions; we conjecture that it is tight for odd $n$, as observed for $n \in \{3, 5, 7\}$; already $n = 9$, the first case admitting a non-cyclic abelian group, remains open. The delicate quantity is the smallest odd multiplicity $k_{\mathsf{URS}}(n)$ (for even $n$), whose behavior seems to be governed by how far the prime factorization of $n$ deviates from a pure power of two"
> — Enrico Iurlano and Günther R. Raidl, *Pairwise Reflection Symmetry in Frequency Rectangles* (`arXiv:2606.28315v2`, Section 4 Conclusion, Nov 2026).

The formalization in [TC1178.lean](../../Boundless/Problems/Curated/TC1178.lean) defines reduced pairwise reflection-symmetric matrices [`IsReducedURS2`](../../Boundless/Problems/Curated/TC1178.lean#L38), fixed-zero abelian group laws [`IsAbelianGroupWithZero`](../../Boundless/Problems/Curated/TC1178.lean#L62), the tightness conjecture [`OddOrderURS2DihedralTightnessConjecture`](../../Boundless/Problems/Curated/TC1178.lean#L80), and a decidable verification [`sanity_n3_example`](../../Boundless/Problems/Curated/TC1178.lean#L107) on $n = 3$ ($\operatorname{Dih}(\mathbb{Z}/3\mathbb{Z})$).

## Known

- Exhaustive QCP/MIP enumeration confirms $|\mathsf{URS}_{\mathrm{red}}(n, 2)| = L(n)$ for $n \in \{3, 5, 7\}$ ($1, 6, 120$ solutions respectively, matching $L(p) = (p - 2)!$ for odd primes), whereas for even $n \ge 4$ non-group-induced solutions already exist for $n = 6$ ($|\mathsf{URS}_{\mathrm{red}}(6, 2)| > L(6)$).
- For odd $n \ge 3$, Proposition 1(ii) proves that all $2n$ rows of any $A \in \mathsf{URS}(n, 2)$ are pairwise distinct permutations of $[n]$.
- Starting at $n = 9$ (the smallest odd order admitting both $\mathbb{Z}_9$ and $\mathbb{Z}_3 \times \mathbb{Z}_3$), the full search space is computationally open and whether all $\mathsf{URS}_{\mathrm{red}}(n, 2)$ arise from $\operatorname{Dih}(A)$ for odd $n \ge 9$ remains open.

In the primary source ([arXiv:2606.28315](https://arxiv.org/abs/2606.28315)), the authors state verbatim: "The resulting experiments reveal that many of them possess an underlying group-theoretic structure which, as we conjecture, may even be unavoidable in certain settings."

## Sources

- Enrico Iurlano and Günther R. Raidl, *Pairwise Reflection Symmetry in Frequency Rectangles*, `arXiv:2606.28315v2` [cs.DM], Nov 2026, https://arxiv.org/abs/2606.28315.
