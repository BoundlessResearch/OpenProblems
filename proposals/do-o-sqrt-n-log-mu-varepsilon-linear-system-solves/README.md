# Do $O(\sqrt{n}\,\log(mU/\varepsilon))$ linear-system solves suffice to solve a box-constrained linear program?

## Question

For a nondegenerate bounded box-constrained linear program $\min\{c^\top x: A^\top x=b,\ \ell\le x\le u\}$ with $A\in\mathbb Q^{m\times n}$ ($n\le m$), a strictly feasible interior point and a certified magnitude bound $U$, an algorithm may at each step solve a normal-equation system $(A^\top D A)y=v$ for a positive diagonal $D$ and branch on the exact solution. Is there a universal constant $C$ such that every such instance can be solved to additive accuracy $\varepsilon$ using at most $C\sqrt n\,\log(mU/\varepsilon)$ linear-system solves?

## Known

Zhao Song, "Faster Linear Programming with $\sqrt{\mathrm{rank}}$ Linear System Solves" (arXiv:2609.30853, September 2026), gives a robust interior-point method solving box-constrained LPs with $O(\sqrt n\,\log^4 m\,\log(mU/\varepsilon))$ solves of systems in $A^\top D A$, improving the Lee–Sidford bound's logarithmic factor from $\log^{13}m$ to $\log^4 m$. The abstract states: "We conjecture that $O(\sqrt n\log(mU/\epsilon))$ such linear-system solves suffice." The paper does not prove the conjectured bound. This concerns the per-solve iteration complexity, distinct from the strongly polynomial LP question of Smale's ninth problem (CS-F-OPT-0003) and from the circuit-diameter conjecture (CS-F-OPT-0040). arXiv and web searches (December 2026) found no resolution.

## Sources

- [Faster Linear Programming with sqrt(rank) Linear System Solves](https://arxiv.org/abs/2609.30853)
