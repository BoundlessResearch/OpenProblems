# Does the chordal graph polytope satisfy the rhombus criterion: is every pair of its vertices an edge or a sum of two other vertices?

## Question

For a graph $G$ on $[n]$ let $c_G$ be its characteristic imset, $c_G(S)=1$ if $|S|\ge2$ and $G|_S$ is complete, else $0$. Let $\mathrm{CGP}_n=\mathrm{conv}\{c_G : G \text{ chordal on } [n]\}$. Is it true that for all chordal $G\ne H$ on $[n]$ the segment $\mathrm{conv}(c_G,c_H)$ is an edge of $\mathrm{CGP}_n$ or there are chordal $G'$, $H'$ with $c_{G'},c_{H'}\notin\{c_G,c_H\}$ and $c_G+c_H=c_{G'}+c_{H'}$? Equivalently, $\mathrm{conv}(c_G,c_H)$ is an edge if and only if no such rhombus exists (the implication from a rhombus to non-edge always holds).

## Known

Linusson and Restadh (Rhombus Criterion and the Chordal Graph Polytope, arXiv:2305.05275, 2023, Conjecture 3.4): "The chordal graph polytope, CGPn, fulfills the rhombus criterion." The abstract adds "We prove that, asymptotically, for almost all pairs of vertices the rhombus criterion holds. We conjecture it to hold for all pairs of vertices." They prove it for pairs of split graphs (Theorem 3.16), for nested pairs G contained in H (Proposition 3.12) and for pairs involving the complete graph, and they report a computer verification for n up to 6 (Section 5). The question of describing the edges of the chordal graph polytope was raised by Studeny, Cussens and Kratochvil. The same paper asks the analogous question (Question 3.1) for the full characteristic imset polytope, true for n up to 5 and false for the tree-skeleton sub-polytope at n=6 (Example 3.22). A scratch linear-programming check in December 2026 (not from the paper) agreed with the criterion for n=3 and n=4 on all pairs (61 chordal graphs and 1830 pairs at n=4) and for n=5 on all pairs without witnesses (822 chordal graphs). Searches of arXiv (ti and all queries, December 2026) and the web found no proof or counterexample.

## Sources

- [Rhombus Criterion and the Chordal Graph Polytope (Linusson, Restadh)](https://arxiv.org/abs/2305.05275)
