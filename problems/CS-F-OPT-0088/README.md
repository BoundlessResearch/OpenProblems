# Additive Resource-Augmentation Approximation Scheme for n-Fold Integer Programming

## Question

Consider an **$n$-fold integer program** ($n$-fold IP) with $n$ bricks, $r$ global linking constraints $\sum_{i=1}^n A_i x_i = b_0$ (with $A_i \in \mathbb{Z}^{r \times t}$), $s$ local constraints $D_i x_i = b_i$ per brick (with $D_i \in \mathbb{Z}^{s \times t}$), variable bounds $0 \le x_i \le u_i$, linear objective $c^\top x$, and largest absolute constraint-matrix entry $\Delta = \max_i \{\|A_i\|_\infty, \|D_i\|_\infty\}$. Exact FPT algorithms for $n$-fold IPs require running time depending on $\Delta$ (namely $f(r, s, t, \Delta) \cdot \operatorname{poly}(|I|)$), which becomes pseudo-polynomial when $\Delta$ is not treated as a parameter.

In the resource-augmentation framework of Brinkop, Chen, Chen, Jansen, and Zhang (STACS 2026), an algorithm runs in time $f(r, s, t, 1/\varepsilon) \cdot \operatorname{poly}(|I|)$—**independent of $\Delta$**—and outputs an integral solution whose objective value is no worse than the exact optimum while slightly violating the constraints. For general IPs with a constant number $m$ of constraints, Brinkop et al. obtain an **additive** constraint violation of $O(\varepsilon \Delta)$; for $n$-fold IPs, however, their algorithm achieves only a **multiplicative** $(1 + \varepsilon)$ constraint relaxation.

**Open Problem (Brinkop, Chen, Chen, Jansen, and Zhang, STACS 2026, Section 5):** Does $n$-fold integer programming admit an **additive** resource-augmentation approximation scheme—running in time $f(r, s, t, 1/\varepsilon) \cdot \operatorname{poly}(|I|)$ independent of $\Delta$, guaranteeing objective value no worse than the exact optimum and additive constraint violation $O(\varepsilon \Delta)$?

## Known

- **Exact FPT algorithms:** Standard Graver-basis / proximity algorithms solve $n$-fold IPs exactly in time $f(r, s, t, \Delta) \cdot \operatorname{poly}(|I|)$, which is pseudo-polynomial when $\Delta$ is large.
- **Resource-augmentation results (STACS 2026):** Brinkop et al. (STACS 2026, `arXiv:2512.24302`) proved that for IPs with $m$ constraints, an integral solution with objective at least $\mathrm{OPT}$ and additive constraint violation at most $O(\varepsilon \Delta)$ can be found in time $f(m, 1/\varepsilon) \cdot \operatorname{poly}(|I|)$. For $n$-fold IPs, they achieved a $(1 + \varepsilon)$ multiplicative resource-augmentation scheme in time $f(r, s, t, 1/\varepsilon) \cdot \operatorname{poly}(|I|)$, leaving the additive analogue for $n$-fold IPs explicitly open.
- **Related 4-block proximity result:** Eisenbrand and Rothvoss obtained an algorithm for 4-block $n$-fold IPs (and hence $n$-fold IPs) whose violation of the linking constraints is bounded by $g(\max_i \|D_i\|_\infty)$, but its running time still depends on $\Delta$ and its error can exceed $\Delta$.
- **Lean 4 formalization note:** Staged prose-only; the batch's `TC1377_NFoldAdditiveApproxScheme` omitted the constraint matrices, right-hand sides, costs, and bounds from `encodeNFold`, parameterized over a free decoder `decodeSol`, and wrongly asked for exact feasibility with running time depending on $\Delta$ (which is already solved exactly in FPT time).

In the primary source ([arXiv:2512.24302](https://arxiv.org/abs/2512.24302)), the authors state verbatim: "The running time is exponential in $m$, and becomes pseudo-polynomial if $m$ is a constant."

## Sources

- Hauke Brinkop, Hua Chen, Lin Chen, Klaus Jansen, and Guochuan Zhang, *Approximation Algorithms for Integer Programming with Resource Augmentation*, 43rd International Symposium on Theoretical Aspects of Computer Science (STACS 2026), LIPIcs Vol. 364, Article 20, pp. 20:1–20:20, [`LIPIcs.STACS.2026.20`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/LIPIcs.STACS.2026.20/LIPIcs.STACS.2026.20.pdf) (Section 5 Conclusion, p. 20:16; full version [`arXiv:2512.24302`](https://arxiv.org/abs/2512.24302)).
