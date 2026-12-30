# Existence of a Polynomial-Time Approximation Scheme (PTAS) for the Weighted Quartet Consensus Problem

## Question

Does the Weighted Quartet Consensus ($\mathrm{WQC}$) problem admit a polynomial-time approximation scheme ($\mathrm{PTAS}$), analogous to the Complete Maximum Quartet Compatibility ($\mathrm{CMQC}$) problem?

Given a collection $\mathcal{T} = \{T_1, \dots, T_k\}$ of unrooted (binary) phylogenetic trees on the same leaf set $X$ of size $n$, the $\mathrm{WQC}$ problem asks for an unrooted binary tree $M$ on $X$ maximizing the total number of shared quartets $\sum_{T \in \mathcal{T}} |Q(M) \cap Q(T)|$. For any $\varepsilon \in (0, 1)$, a $\mathrm{PTAS}$ would run in time $\mathrm{poly}(n, k)$ (for fixed $\varepsilon$) and return a binary tree $M$ achieving at least $(1 - \varepsilon) \cdot \mathrm{OPT}(\mathcal{T})$.

## Known

- Lafond and Scornavacca (CPM 2017 / Theoretical Computer Science 2019) proved that $\mathrm{WQC}$ is $\mathrm{NP}$-hard (even when all input trees are binary) via a reduction from Cyclic Ordering.
- For $\mathrm{CMQC}$ (the special case where each $4$-taxon subset has a single quartet of weight $1$), Jiang, Kearney, and Li gave a $\mathrm{PTAS}$, which extends to $\mathrm{WQC}$ only when the number of input trees $k$ is constant.
- Lafond and Scornavacca derandomized the $1/3$-approximation for $\mathrm{WQC}$ and combined it with a $2$-approximation for the minimization version $\mathrm{WMQI}$ to obtain a deterministic $1/2$-factor approximation algorithm for $\mathrm{WQC}$ running in $O(k^2 n^2 + k n^4 + n^5)$ time.
- Whether $\mathrm{WQC}$ admits a $\mathrm{PTAS}$ when the number of input trees $k$ is unbounded remains open (Section 7 Conclusion, p. 28:12). (Note: an early October 2016 preprint `arXiv:1610.00505v1` initially suggested a $\mathrm{PTAS}$, which was retracted in `arXiv:1610.00505v2`, CPM 2017, and TCS 2019 where the $\mathrm{PTAS}$ question was explicitly left open.)

In the primary source ([arXiv:1610.00505](https://arxiv.org/abs/1610.00505)), the authors state verbatim: "In phylogenetics, the consensus problem consists in summarizing a set of phylogenetic trees that all classify the same set of species into a single tree."

## Sources

- Manuel Lafond and Céline Scornavacca, "On the Weighted Quartet Consensus Problem", *28th Annual Symposium on Combinatorial Pattern Matching (CPM 2017)*, LIPIcs Vol. 78, Article 28, pp. 28:1–28:18 (`10.4230/LIPIcs.CPM.2017.28`), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol078-cpm2017/LIPIcs.CPM.2017.28/LIPIcs.CPM.2017.28.pdf).
- Manuel Lafond and Céline Scornavacca, "On the weighted quartet consensus problem", *Theoretical Computer Science* 769 (2019), 1–17; [`arXiv:1610.00505v2`](https://arxiv.org/abs/1610.00505).
