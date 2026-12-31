# Fuchs' Problem on Realizing Groups as Unit Groups of Commutative and Finite Rings

## Question

For an associative unital ring $R$, let $R^\times$ denote its multiplicative group of units. A group $G$ is called **realizable** (over commutative rings, or over finite rings) if there exists a ring $R$ in the corresponding class such that $R^\times \cong G$.

**Open Problem (Fuchs, 1960, Problem 72; Swartz and Werner, 2020/2021, Abstract & Section 1):**
1. **Fuchs' original problem:** Characterize all abelian groups $G$ that can be realized as the group of units $R^\times$ of a commutative unital ring $R$.
2. **Finite-ring generalization:** More generally, characterize all finite groups $G$—and, as a central bottleneck for nilpotent groups, all finite $2$-groups—that can be realized as the group of units $R^\times$ of a finite associative unital ring $R$.

## Known

- **Cyclic and odd-order groups (completely classified):** Gilmer (1963) classified all finite commutative rings with cyclic unit group, and Pearson and Schneider (1970) classified all finite cyclic groups realizable as unit groups of commutative rings. Ditor (1971) described all realizable finite groups of odd order.
- **Simple, symmetric, alternating, dihedral, and indecomposable abelian groups:** Davis and Occhipinti (2014) determined all realizable finite simple groups as well as all realizable alternating and symmetric groups. Chebolu and Lockridge resolved Fuchs' problem for indecomposable abelian groups (2015) and dihedral groups (2017), and initiated a systematic study for $p$-groups (2019), proving that for any fixed rank $n$ only finitely many abelian $2$-groups of rank $n$ are realizable in characteristic $2$.
- **Finite $2$-groups (Swartz and Werner, 2020/2021):** Because a finite nilpotent group is the direct product of its Sylow subgroups and odd-order groups are handled by Ditor's theorem, classifying realizable finite $2$-groups is a key step toward classifying realizable nilpotent groups (building on Dolžan's 2009 characterization of finite rings with nilpotent unit group). Swartz and Werner proved that all $2$-groups of exponent $2$ or $4$ are realizable in characteristic $2$, along with many $2$-groups of exponent $4$ and nilpotency class $3$, while exhibiting a $2$-group of exponent $4$ and nilpotency class $4$ that is not realizable in characteristic $2$. They also proved that no $2$-group with a self-centralizing element of order $\ge 8$ is realizable in characteristic $2^m$, so no indecomposable nonabelian $2$-group with such an element is the unit group of a finite ring.
- **Related open sub-question (Swartz and Werner, Question 6.11):** If $G$ is a nonabelian $2$-group that is not realizable, does there always exist a $2$-group $H$ such that $G \times H$ is realizable? (For abelian $G$, such an $H$ always exists by Del Corso and Dvornicich, 2018.)
- **Continued openness through 2026:** Both the general abelian classification (Fuchs' original problem) and the classification of realizable finite groups / finite $2$-groups remain open as of late 2026 (see e.g. Chebolu's 2025 overview and Elliott's 2026 work on quasi-cyclic groups).
- **Lean 4 formalization note:** Staged prose-only; the supplied `FoundationalMathematics.lean` (`OpenProblem_FM702_FuchsUnitGroupCharacterization`) asks for the existence of an isomorphism-invariant predicate `P` satisfying `P G <-> IsCommRingUnitGroup G`, which is tautologically provable by taking `P := IsCommRingUnitGroup`.

In the primary source ([arXiv:1904.07901](https://arxiv.org/abs/1904.07901)), the authors state verbatim: "To date, the question remains open, although significant progress has been made."

## Sources

- Eric Swartz and Nicholas J. Werner, *Fuchs' problem for $2$-groups*, *Journal of Algebra* 556 (2020), 225–245, [`arXiv:1904.07901v3`](https://arxiv.org/abs/1904.07901) [math.RA], May 26, 2021 (Abstract, p. 1; Section 1, pp. 1–2; Question 6.11, p. 25).
- László Fuchs, *Abelian Groups*, International Series of Monographs on Pure and Applied Mathematics, Pergamon Press, New York, 1960 (Problem 72, p. 299).
- Sunil K. Chebolu and Keir Lockridge, *Fuchs' problem for $p$-groups*, *Journal of Pure and Applied Algebra* 223(11) (2019), 4656–4686, [`doi:10.1016/j.jpaa.2019.02.008`](https://doi.org/10.1016/j.jpaa.2019.02.008).
- Ilaria Del Corso and Roberto Dvornicich, *On Fuchs' Problem about the group of units of a ring*, *Bulletin of the London Mathematical Society* 50(2) (2018), 274–292, [`doi:10.1112/blms.12138`](https://doi.org/10.1112/blms.12138).
- S. Z. Ditor, *On the group of units of a ring*, *American Mathematical Monthly* 78 (1971), 522–523.
