# Does the height $\operatorname{ht}(Q)$ alone bound the arrow multiplicities needed to mutate a rank-four mutation-acyclic quiver to an acyclic one?

## Question

A rank-four quiver is a skew-symmetric integer exchange matrix $B$ on four vertices with height $\operatorname{ht}(Q)=\max_{i,j}|B_{ij}|$ (the largest arrow multiplicity); mutation is the Fomin-Zelevinsky rule and $Q$ is mutation-acyclic if some mutation sequence reaches an acyclic quiver. The authors prove that a mutation-acyclic four-vertex $Q$ reaches an acyclic quiver along a path whose intermediate arrow multiplicities never exceed $\max\{\operatorname{ht}(Q),m(Q)\}$, where $m(Q)$ is the Markov invariant, and verify for $\operatorname{ht}(Q)\le 3$ that $\operatorname{ht}(Q)$ alone suffices. Is it true that every mutation-acyclic rank-four quiver $Q$ can be mutated to an acyclic quiver along a path whose intermediate quivers never have an arrow multiplicity exceeding $\operatorname{ht}(Q)$?

## Known

Kymani T. K. Armstrong-Williams, Edward Hirst, Blake Jackson and Kyu-Hwan Lee (arXiv:2610.36179, "Mutation-acyclicity in rank four is decidable but not semialgebraic", math.CO, 26 October 2026) prove decidability of mutation-acyclicity for four-vertex quivers through the $\max\{\operatorname{ht}(Q),m(Q)\}$ bound, giving a search over $O(h^{24})$ states; the conjectured height-only bound would cut this to $O(h^{6})$. They verify the height-only bound for all four-vertex quivers of height at most three, show that for every $n\ge 4$ no fixed semialgebraic criterion decides mutation-acyclicity of $n$-vertex quivers (unlike rank three), and correct the height-at-most-two criterion of their earlier work. The quote is "We conjecture that ht(Q) alone suffices as the bound, which would reduce the search to O(h^6) states, and we verify this for all four-vertex quivers of height at most three." Related work by the same group machine-learns mutation-acyclicity (arXiv:2411.04209), and Neville (arXiv:2409.17832) shows mutation-acyclic quivers are totally proper. arXiv searches (ti:"mutation-acyclic"; all:"rank four" "quiver" "height") and a web search in December 2026 found no proof of the height-only conjecture, which was posted in October 2026 and is open.

## Sources

- [Mutation-acyclicity in rank four is decidable but not semialgebraic](https://arxiv.org/abs/2610.36179)
