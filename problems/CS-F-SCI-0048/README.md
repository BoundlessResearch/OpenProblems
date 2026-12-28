# Does $D_n/W_n\to1$ as $n\to\infty$ through $n\equiv2\pmod4$ (Ehlich–Wojtas bound)?

## Question

Let $D_n=\max\{|\det M|:M\in\{\pm1\}^{n\times n}\}$ and $W_n=(2n-2)(n-2)^{(n-2)/2}$. Does $D_n/W_n\to1$ as $n\to\infty$ through all $n\equiv2\pmod4$?

## Known

Egan, Kotsireas, London and Ó Catháin (arXiv:2610.27175, v1 October, v2 November, and v3 December 2026) list this as the second question of Problem 7 and quote it as: "Does $D_n/W_n\to1$ as $n\to\infty$ through all $n\equiv2\bmod4$?" They note that the best general bound is due to Brent, Osborn and Smith: $D_n/W_n>1/\pi$ for large $n$ whenever a Hadamard matrix of order $n-2$ exists; that $W_n$ can be attained only if $2n-2$ is a sum of two squares; and that Momihara–Suda–Xiang and Li–Momihara–Xiang built infinite families with $|\det M|\ge\frac{n-2}{n-1}W_n$ whose orders have density zero. Sanity check (supporting evidence only): $D_6=160=W_6$ and $D_{10}=73728=W_{10}$ were reproduced by a hill-climb search. Relation to the site: this is the $n\equiv2\pmod4$ half of Problem 7; the formalization does not cover its first question ($n\equiv3\pmod4$, ratio to Ehlich's bound $E_n$). Problem 5 (Barba's bound, odd $n$) is CS-F-SCI-0006 and Problem 6 (Ehlich's bound, $n\equiv3\pmod4$) is CS-F-SCI-0009; the Hadamard conjecture is CS-G-MM-0001. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Recent progress in the construction of Hadamard matrices](https://arxiv.org/abs/2610.27175)
