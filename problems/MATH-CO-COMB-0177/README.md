# Existence of a Bobs-Only Extent (Peal) of Erin Triples on Seven Bells

## Question

In change ringing on $n = 7$ changing bells (known as **Triples**, traditionally rung on $8$ bells with the tenor fixed last), a *row* is a permutation of $\{1, 2, 3, 4, 5, 6, 7\}$ starting from *rounds* $(1, 2, 3, 4, 5, 6, 7)$. Each transition swaps three disjoint adjacent pairs of places while leaving one odd-numbered place fixed, giving four generators in place notation:
$$p_1 = (23)(45)(67), \quad p_3 = (12)(45)(67), \quad p_5 = (12)(34)(67), \quad p_7 = (12)(34)(56).$$

In **Erin Triples** (introduced by Gabriel Lindoff in 1908), every block of six changes (a *six*) follows the template $(3, 1, 3, 1, 3, x)$—that is, $(p_3, p_1, p_3, p_1, p_3)$ followed by either a **plain** $x = p_7$ or a **bob** $x = p_5$. A *full peal* (or *extent*) visits all $7! = 5040$ rows exactly once before returning to rounds.

**Open Problem (`arXiv:1702.02623v1`, Abstract & Section 1):** Does there exist a *bobs-only* full peal of Erin Triples on seven bells—equivalently, a choice of calls $c \in \{p_5, p_7\}^{840}$ such that repeating $(p_3, p_1, p_3, p_1, p_3, c_k)$ for $k = 0, \dots, 839$ generates all $5040$ permutations distinctly and returns to rounds at step $5040$?

## Known

- Without bobs, plain Erin Triples repeats after $42$ changes. Equivalently, partitioning the $2520$ even permutations into $840$ clumps of size $3$ sharing their last four elements turns bobs-only Erin Triples into finding an $840$-cycle visiting every clump once in a $2$-regular digraph (`Erin1` in Haythorpe and Johnson, with $13{,}440$ vertices and $21{,}840$ edges in its undirected Hamiltonian-cycle reduction).
- By contrast, Thompson (1886), Rankin, and Swan proved that no bobs-only peal exists for Grandsire Triples, whereas Wyld (1994) and Johnson and Saddleton (1995) proved existence for bobs-only Stedman Triples.
- For Erin Triples, Haythorpe and Johnson (`arXiv:1702.02623v1`, Table 1) ruled out all multi-part symmetric bobs-only peals for $k \in \{3, 4, 5, 6, 7, 10, 20, 21\}$ (`NH`), showed the $2$-part graph `Erin2` is Hamiltonian (giving a half-peal rather than a full peal, matching Johnson's half-peal CompLib `#65019`), and noted Philip Saddleton's near-solution deviating in just two of $5040$ changes (CompLib `#29016`).
- Donald E. Knuth (Apr 2026) highlighted bobs-only Erin Triples as an open problem and encoded its clump-cycle structure via SAT with CEGAR cut-set refinement (`hamsat-erin.ch`), reporting that the 1-part full-peal question (`Erin1`) remains unsolved.

In the primary source ([arXiv:1702.02623](https://arxiv.org/abs/1702.02623)), the authors state verbatim: "In particular, we consider the methods of bobs-only Stedman Triples and Erin Triples; the existence of the latter is still an open problem."

## Sources

- Michael Haythorpe and Andrew Johnson, "Change Ringing and Hamiltonian Cycles: The Search for Erin and Stedman Triples", *Electronic Journal of Graph Theory and Applications* 7 (2019), 61–75 ([arXiv:1702.02623v1](https://arxiv.org/abs/1702.02623), Feb 2017), Abstract and Introduction.
- Donald E. Knuth, "Erin Triples With Bobs", Stanford Computer Science Department note (Apr 18, 2026; rev. Apr 22, 2026), [erin-bobs.pdf](https://www-cs-faculty.stanford.edu/~knuth/papers/erin-bobs.pdf).
