# Is fractional monotone block sensitivity $O(\log^2\mathrm{spar}(f))$?

## Question

For $f:\{0,1\}^n\to\{0,1\}$ and $x\in\{0,1\}^n$, $\mathrm{fmbs}(f,x)$ is the fractional block sensitivity of the restriction $f_x$ at $0$: the maximum of $\sum_B w_B$ over $w\ge0$ supported on nonempty sets $B$ of zero-coordinates of $x$ with $f(x\oplus 1_B)\ne f(x)$, subject to $\sum_{B\ni i}w_B\le1$ for all $i$. Let $\mathrm{fmbs}(f)=\max_x\mathrm{fmbs}(f,x)$, and let $\mathrm{spar}(f)$ be the number of nonzero coefficients of nonempty monomials in the real multilinear polynomial of $f$. Is $\mathrm{fmbs}(f)=O(\log^2\mathrm{spar}(f))$ for all Boolean functions?

## Known

Byramji, Jha, Kayal and Mittal (Relations between monotone complexity measures based on decision tree complexity, arXiv:2406.07859v2, COCOON 2024) pose Open Question 4.1: \"Can we prove that for any Boolean function f : {0,1}^n → {0,1}, fmbs(f) = O(log(spar(f))^2)?\" Known: $\mathrm{mbs}(f)=O(\log^2\mathrm{spar}(f))$ (Knop, Lovett, McGuire and Yuan) and $\mathrm{fmbs}(f)=O(\mathrm{mbs}(f)^2)$, so $\mathrm{fmbs}(f)=O(\log^4\mathrm{spar}(f))$. The question belongs to the log-rank line of work for AND-functions, where better bounds would sharpen $D^{cc}(f\circ\mathrm{AND}_2)=O(\log^5\mathrm{spar}(f)\log n)$. Searches of arXiv (monotone block sensitivity; sparsity with block sensitivity) and a web search in December 2026 found no answer; arXiv:2602.01042 does not address it. Related site entries: CS-F-CPLX-0056 (is block sensitivity at most quadratic in sensitivity?), another polynomial-relation question about block sensitivity, and CS-F-CPLX-0317 (XOR log-rank).

## Sources

- [Relations between monotone complexity measures based on decision tree complexity](https://arxiv.org/abs/2406.07859)
