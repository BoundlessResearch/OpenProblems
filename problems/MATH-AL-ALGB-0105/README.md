# Does the height $\operatorname{ht}(Q)$ alone bound the arrow multiplicities needed to mutate a rank-four mutation-acyclic quiver to an acyclic one?

## Question

A rank-four quiver is a skew-symmetric integer exchange matrix $B$ on four vertices with height $\operatorname{ht}(Q)=\max_{i,j}|B_{ij}|$ (the largest arrow multiplicity); mutation is the Fomin–Zelevinsky rule and $Q$ is mutation-acyclic if some mutation sequence reaches an acyclic quiver. The authors prove that a mutation-acyclic four-vertex $Q$ reaches an acyclic quiver along a path whose intermediate arrow multiplicities never exceed $\max\{\operatorname{ht}(Q),m(Q)\}$, where $m(Q)$ is the Markov invariant, and verify for $\operatorname{ht}(Q)\le 3$ that $\operatorname{ht}(Q)$ alone suffices. Is it true (Conjecture 5.5) that every mutation-acyclic rank-four quiver $Q$ can be mutated to an acyclic quiver along a path whose intermediate quivers never have an arrow multiplicity exceeding $\operatorname{ht}(Q)$?

## Known

Kymani T. K. Armstrong-Williams, Edward Hirst, Blake Jackson, and Kyu-Hwan Lee ("Mutation-acyclicity in rank four is decidable but not semialgebraic", arXiv:2610.36179, math.CO, 26 October 2026) prove decidability of mutation-acyclicity for four-vertex quivers through the $\max\{\operatorname{ht}(Q),m(Q)\}$ bound, giving a search over $O(h^{24})$ states (for $h \ge 1$); the conjectured height-only bound (Conjecture 5.5) would cut this to $O(h^{6})$. They verify the height-only bound for all four-vertex quivers of height at most three, show that for every $n\ge 4$ no fixed semialgebraic criterion decides mutation-acyclicity of $n$-vertex quivers (unlike rank three), and correct the height-at-most-two criterion of their earlier work. The quote is: "We conjecture that ht(Q) alone suffices as the bound, which would reduce the search to O(h^6) states, and we verify this for all four-vertex quivers of height at most three."

Related work by the same group machine-learns mutation-acyclicity (arXiv:2411.04209, published in *J. Computational Algebra* Vol. 15, 2025, doi:10.1016/j.jaca.2025.100040), and Neville (arXiv:2409.17832v2, 23 October 2025; see also Fomin–Neville, *Adv. Math.* 500, 2026, 111059) studies the totally proper wiggle class of mutation-acyclic quivers. As of December 2026, note an unverified, non-peer-reviewed AI-assisted Hexagon preprint by Qiyue Tang ("Height-bounded mutation to acyclic quivers on four vertices", hexagon:2611.00181v2, v1 7 Nov / v2 16 Nov 2026, https://hexagonmath.org/2611.00181v2; see also hexagon:2611.00163v2) claiming progress; because this preprint has not been peer-reviewed or independently verified, the problem remains `open`.

## Sources

- [Mutation-acyclicity in rank four is decidable but not semialgebraic](https://arxiv.org/abs/2610.36179)
- [Machine Learning Mutation-Acyclicity (J. Computational Algebra 15, 2025)](https://arxiv.org/abs/2411.04209)
- [Neville, arXiv:2409.17832v2](https://arxiv.org/abs/2409.17832)
- [Qiyue Tang, unrefereed preprint hexagon:2611.00181v2](https://hexagonmath.org/2611.00181v2)
