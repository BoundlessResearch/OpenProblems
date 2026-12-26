# Does List $H$-Coloring parameterized by vertex cover admit a tight $O(k^{d^*(H)})$-vertex kernel for every fixed graph $H$?

## Question

Let $H$ be a fixed (possibly looped) graph and let $d^*(H)$ be the maximum order of a lower bound structure in $H$ (Definition 9 of Piecyk et al.): a set $L\subseteq V(H)$ together with distinct $x_1,\dots,x_d\in V(H)$ and $x_1',\dots,x_d'\in V(H)$, each pair $x_i,x_i'$ neighborhood-incomparable, such that $\{x_1,\dots,x_d\}$ has no common neighbor in $L$ but replacing any nonempty subset of the $x_i$ by $x_i'$ creates a common neighbor in $L$. In the List $H$-Coloring problem one is given a graph $G$ with lists $L(v)\subseteq V(H)$ and must decide whether there is a list homomorphism $G\to H$. Parameterized by the vertex-cover number $k$ of $G$, does List $H$-Coloring admit, for every fixed $H$, a polynomial-time kernelization producing an equivalent instance with $O(k^{d^*(H)})$ vertices?

## Known

Piecyk, Pieterse, Rzążewski and Wahlström (arXiv:2507.12005, IPEC 2025) define two integral invariants $d^*(H)\le c^*(H)\le d^*(H)+1$, prove a kernel with $O(k^{c^*(H)})$ vertices, and show there is no kernel of size $O(k^{d^*(H)-\varepsilon})$ for any $\varepsilon>0$ unless the polynomial hierarchy collapses. They establish that $d^*(H)$ is the tight exponent for some graph classes and write: "We conjecture that this holds in general." The conjectured tight bound, a kernel with $O(k^{d^*(H)})$ vertices for every $H$, is open; the gap is between the proven upper exponent $c^*(H)$ and the lower-bound exponent $d^*(H)$, and the $k^{d^*(H)}$ lower bound is already a theorem. List $H$-Coloring is NP-hard in general (Feder-Hell-Huang). The nearest site entry, CS-F-CPLX-0168 (dichotomy for promise CSPs), concerns a different problem. Searches of arXiv and the web in December 2026 found no resolution.

## Sources

- [Kernelization for list H-coloring for graphs with small vertex cover](https://arxiv.org/abs/2507.12005)
