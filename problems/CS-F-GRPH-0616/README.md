# Local list-colouring version of Reed's conjecture — does $|L(v)|\ge\lceil\frac{1}{2}(d(v)+1+\omega(v))\rceil$ for every vertex force an $L$-colouring (Kelly–Postle)?

## Question

For a graph $G$ with list-assignment $L$, let $d(v)$ be the degree of $v$ and $\omega(v)$ the size of the largest clique containing $v$. Kelly and Postle conjecture that if $|L(v)|\ge\lceil\frac{1}{2}(d(v)+1+\omega(v))\rceil$ for every vertex $v$ of $G$, then $G$ is $L$-colourable. Is this true?

## Known

Kelly and Postle ("A local epsilon version of Reed\'s Conjecture", arXiv:1911.02672; v2 corrigendum June 2021; J. Combin. Theory Ser. B, DOI 10.1016/j.jctb.2019.08.001) state it verbatim: "Namely, we conjecture that if $G$ is a graph with list-assignment $L$ such that for each vertex $v$ of $G$, $|L(v)| \geq \lceil \frac{1}{2}(d(v) + 1 + \omega(v))\rceil$, where $d(v)$ is the degree of $v$ and $\omega(v)$ is the size of the largest clique containing $v$, then $G$ is $L$-colorable." Their main result is only an $\varepsilon$ version of this conjecture, proven under mild assumptions (with density corollary $\varepsilon\le\alpha^2/1350$ in the abstract of v2); the conjecture itself is open. If true it implies Reed\'s conjecture and its global list-chromatic form. This is the stronger LOCAL version of the site entry CS-F-GRPH-0149 (global list-chromatic Reed bound $\chi_\ell(G)\le\lceil\frac{1}{2}(\Delta+1+\omega)\rceil$, arXiv:1803.01051): the per-vertex local hypothesis implies the global bound, but not conversely, so the two are distinct problems. arXiv and web searches in December 2026 (including arXiv:2612.39835) found no proof or counterexample.

## Sources

- [A local epsilon version of Reed's Conjecture](https://arxiv.org/abs/1911.02672)
- [A local epsilon version of Reed's Conjecture (JCTB, DOI 10.1016/j.jctb.2019.08.001)](https://doi.org/10.1016/j.jctb.2019.08.001)
