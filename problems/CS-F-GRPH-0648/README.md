# Existence of $\{1, 4\}$-Factors in Every 5-Regular Pseudograph

## Question

Does every finite $5$-regular general graph (pseudograph, allowing self-loops and parallel edges, where each self-loop contributes $2$ to its vertex's degree) contain a $\{1, 4\}$-factor — that is, a spanning subgraph $F \subseteq G$ in which every vertex $v \in V(G)$ has degree $\deg_F(v) \in \{1, 4\}$?

In Kolisetty, Le, Volkovich, and Yannakakis (*FSTTCS 2019*, `LIPIcs.FSTTCS.2019.21`, Section 1.1, p. 21:3; following Section 2.1's convention that graphs allow self-loops and parallel edges), the authors state:

> "There are specific sets S, for which it is an open problem in graph theory whether every (2ℓ + 1)-regular graph has an S-factor. A simple concrete example is the case of S = {1, 4} for degree-5 graphs (the conjecture in this case is that there is always an S-factor)."

Immediate next sentence:

> "The theorem tells us that, even though we may not know the answer to the open problem for a particular S, if it does not hold trivially for all graphs and there is a counterexample, then the corresponding S-factor problem is NP-hard; that is, there is a way to use any counterexample (as a black box) to generate an NP-hardness reduction."

## Known

- **Complexity dichotomy (`LIPIcs.FSTTCS.2019.21`)**: Kolisetty, Le, Volkovich, and Yannakakis completely classify the complexity of deciding whether a $2\ell$-regular graph has an $S$-factor, and prove that for $(2\ell+1)$-regular graphs the $S$-factor problem is in $\mathrm{P}$ whenever $S$ is a zebra $\{p, p+2, \dots, p+2r\}$ or every $(2\ell+1)$-regular graph has an $S$-factor, and $\mathrm{NP}$-hard otherwise. Thus determining whether every $5$-regular graph has a $\{1, 4\}$-factor settles whether finding $\{1, 4\}$-factors on $5$-regular graphs is trivially in $\mathrm{P}$ or $\mathrm{NP}$-hard.
- **Structural results on minimal counterexamples (`arXiv:1603.09384`)**: Bernshteyn, Khormali, Martin, Rollin, Rorabaugh, Shan, and Uzzell (Conjecture 1.4, Theorem `le:5regDEAL-factor` and Theorem `minNo41factor`) prove that Akbari and Kano's $\{r-t, t\}$-factor conjecture (which fails for $r \ge (t+1)(t+2)$, Axenovich–Rollin 2015) has $(r, t) = (5, 1)$ as its smallest open case, and show that any vertex-minimal $5$-regular pseudograph without a $\{1, 4\}$-factor must be connected, have no parallel non-loop edges, contain no $K_4$, and contain **at least $5$ self-loops** (highlighting why restricting the conjecture to simple graphs leaves out the core pseudograph obstructions).

In the primary source ([arXiv:1603.09384](https://arxiv.org/abs/1603.09384)), the authors state verbatim: "An $(r-1,1)$-coloring of an $r$-regular graph $G$ is an edge coloring such that each vertex is incident to $r-1$ edges of one color and $1$ edge of a different color."

## Sources

- Sanjana Kolisetty, Linh Le, Ilya Volkovich, and Mihalis Yannakakis, *"The Complexity of Finding S-Factors in Regular Graphs"*, 39th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2019), LIPIcs Vol. 150, Article 21, pp. 21:1–21:12, Section 1.1 & Section 2.1. [DOI:10.4230/LIPIcs.FSTTCS.2019.21](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.21)
- Anton Bernshteyn, Omid Khormali, Ryan R. Martin, Jonathan Rollin, Danny Rorabaugh, Songling Shan, and Andrew J. Uzzell, *"Regular colorings and factors of regular graphs"*, [arXiv:1603.09384v1](https://arxiv.org/abs/1603.09384) (2016), Conjecture 1.4.
