# Is the integrality gap of the subtour LP for the (1,2)-TSP at most $10/9$?

## Question

Let $n\ge3$ and let $c$ be a symmetric cost function on the edges of the complete graph $K_n$ with every $c_{ij}\in\{1,2\}$. The subtour elimination LP is $\min\{\sum_e c_e x_e : x(\delta(v))=2\ \forall v,\ x(\delta(S))\ge2\ \forall\,\emptyset\ne S\subsetneq V,\ 0\le x\le1\}$. Is the cost of an optimal Hamiltonian cycle always at most $\tfrac{10}{9}$ times the optimal value of this LP?

## Known

Jiawei Qian, Frans Schalekamp, David P. Williamson and Anke van Zuylen ("On the Integrality Gap of the Subtour LP for the 1,2-TSP", arXiv:1107.1630; LATIN 2012 and Math. Program. 2015) state verbatim: "We conjecture that when all edge costs $c_{ij}\in\{1,2\}$, the integrality gap is $10/9$." A nine-city example shows that the gap is at least $10/9$, so the question is the matching upper bound. They prove the conjecture when the optimal subtour LP solution has a certain structure, obtain $7/6$ under a weaker structural assumption (an analogue of a conjecture of Schalekamp, Williamson and van Zuylen), prove the unconditional bound $5/4$ (the first bound below $4/3$ for an interesting special case of the TSP), and verify $10/9$ computationally for all instances with at most $12$ cities. Their argument builds on the proof of the Boyd-Carr conjecture (Schalekamp, Williamson and van Zuylen, arXiv:1107.1628). Mnich and Momke ("Improved integrality gap upper bounds for TSP with distances one and two", arXiv:1312.2502) obtain the tight bound $10/9$ for instances whose fractional LP value equals $n$ and which have an optimal solution with subcubic support, and $5/4$ and $7/6$ (half-integral case) with one extra cutting plane. The problem is the $\{1,2\}$-cost case of the four-thirds conjecture for metric TSP (CS-F-OPT-0001). arXiv and web searches in December 2026 found no resolution.

## Sources

- [On the Integrality Gap of the Subtour LP for the 1,2-TSP](https://arxiv.org/abs/1107.1630)
- [Improved integrality gap upper bounds for TSP with distances one and two](https://arxiv.org/abs/1312.2502)
