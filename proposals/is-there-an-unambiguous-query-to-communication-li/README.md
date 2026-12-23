# Is there an unambiguous query-to-communication lifting theorem?

## Question

For $f:\{0,1\}^n\to\{0,1\}$, let $\mathrm{UC}_1(f)$ be the least width of an unambiguous DNF computing $f$. For a two-party function $F$, let the unambiguous communication complexity $\mathrm U_1(F)=\log_2\mathrm{Par}_1(F)$, where $\mathrm{Par}_1(F)$ is the least number of pairwise disjoint rectangles partitioning $F^{-1}(1)$. Is there, for each $n$, a gadget $g:\{0,1\}^b\times\{0,1\}^b\to\{0,1\}$ with $b=O(\log n)$ such that $\mathrm U_1(f\circ g^n)\ge\Omega(\mathrm{UC}_1(f))$ for every $f$?

## Known

Göös, Kiefer and Yuan (Lower Bounds for Unambiguous Automata via Communication Complexity, ICALP 2022, arXiv:2109.09155, §3): "It is an open problem to prove an unambiguous lifting theorem. That is, it is not known whether the unambiguous communication complexity of f∘gⁿ is at least Ω(UC₁(f))." They work around it with conical juntas, which do admit lifting. Lifting theorems with $O(\log n)$-bit index or inner-product gadgets are known for deterministic, randomized and nonnegative-rank measures, but not for unambiguous protocols. Pabbaraju (Optimal Unambiguous DNFs and Alon–Saks–Seymour, arXiv:2608.02533, SODA 2027) proves a constant-gadget lifting theorem only for a special family of unambiguous DNFs, lifting 0-certificate complexity to the 0-cover number; this is not an unambiguous lifting theorem. Searches of arXiv (unambiguous with lifting; unambiguous DNF in titles; unambiguous communication with lifting) and a web search in December 2026 found no general result. Related site entries: CS-F-CPLX-0206 (deterministic lifting with a constant-size gadget) and CS-F-CPLX-0250 (depth-to-size lifting).

## Sources

- [Lower Bounds for Unambiguous Automata via Communication Complexity](https://arxiv.org/abs/2109.09155)
- [Optimal Unambiguous DNFs and Alon-Saks-Seymour](https://arxiv.org/abs/2608.02533)
