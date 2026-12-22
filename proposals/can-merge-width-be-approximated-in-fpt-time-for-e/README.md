# Can merge-width be approximated in FPT time: for each radius $r$, compute a merge sequence of radius-$r$ width bounded by a function of $\mathrm{mw}_{r'}(G)$ in time $f(\mathrm{mw}_{r'}(G))\cdot n^{O(1)}$?

## Question

A merge sequence of a graph $G=(V,E)$ is a sequence $(\mathcal P_1,R_1),\dots,(\mathcal P_m,R_m)$ of partitions of $V$, from the partition into singletons to $\{V\}$, each coarser than the previous one, and growing sets $R_t$ of resolved vertex pairs, such that for every $t$ and all parts $A,B\in\mathcal P_t$ (possibly $A=B$) the unresolved pairs between $A$ and $B$ are either all edges or all non-edges. Its radius-$r$ width is the maximum over $t$ and $v$ of the number of parts of $\mathcal P_t$ meeting the ball of radius $r$ around $v$ in the graph $(V,R_{t+1})$; $\mathrm{mw}_r(G)$ is the least radius-$r$ width of a merge sequence. Is there, for every $r\ge1$, a radius $r'$, functions $f,g$ and an algorithm that, given $G$ and $w\ge\mathrm{mw}_{r'}(G)$, computes in time $f(w)\cdot|V|^{O(1)}$ a merge sequence of $G$ of radius-$r$ width at most $g(w)$?

## Known

Drabik, Dumas, Geniet, Nowakowski, Pilipczuk and Toruńczyk, "Variants of Merge-Width and Applications" (arXiv:2602.23867v1, 2026), write: "A central open question is whether merge-width can be efficiently approximated." Their Theorem 1.4 gives the first non-trivial approximation: in time $2^n\cdot n^{O(1)}$ a merge sequence of radius-$r$ width at most $f(\mathrm{mw}_{734r}(G))$ with $f(\ell)\le\ell^{O(\ell)}$. Dreier and Toruńczyk (arXiv:2502.18065) prove FO model checking FPT on classes of bounded merge-width assuming the witnessing construction sequence is part of the input, so an FPT approximation would remove this assumption. Dreier, Mählmann, Pilipczuk and Toruńczyk (arXiv:2611.06804, Nov 2026) compute in nearly cubic time merge sequences witnessing "almost bounded" (width $n^{o(1)}$) merge-width on monadically dependent classes, which does not bound the width by a function of the merge-width. Related site entries: CS-F-GRPH-0371, CS-F-GRPH-0372 and CS-F-GRPH-0548 (other merge-width questions). Dreier, Mählmann, and Toruńczyk (`arXiv:2611.08143v2`, 18 December 2026) subsequently proved unconditional FPT FO model checking on monadically dependent classes via almost-bounded merge sequences from `arXiv:2611.06804`, while explicitly confirming (§§1.2, 2) that approximating bounded-width merge sequences for bounded merge-width remains open as of December 2026.

## Sources

- [Variants of Merge-Width and Applications](https://arxiv.org/abs/2602.23867)
- [Merge-width and First-Order Model Checking](https://arxiv.org/abs/2502.18065)
- [Monadically Dependent Graph Classes Have Almost Bounded Merge-Width](https://arxiv.org/abs/2611.06804)
- [Dreier, Mählmann & Toruńczyk, Unconditional FPT FO Model Checking on Monadically Dependent Classes (arXiv:2611.08143v2)](https://arxiv.org/abs/2611.08143)
