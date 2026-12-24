# Is there a polynomial-time $\mathrm{poly}(d)$ asymptotic approximation for $d$-dimensional geometric bin packing?

## Question

In $d$-dimensional geometric bin packing, $n$ axis-parallel boxes with rational side lengths in $(0,1]$ must be packed without rotation and without overlap into the fewest unit cubes $[0,1]^d$. Are there constants $C,r$ such that for every fixed $d$ there is a polynomial-time algorithm (allowing time $n^{f(d)}$ in the fixed-$d$ regime; cf. the uniform $\mathrm{poly}(n,d,L)$ regime discussed below, where $L$ is the encoding length of the rational side lengths) that outputs a packing using at most $C\,d^r\,\mathrm{OPT}+c_d$ bins, where $c_d$ depends only on $d$?

## Known

Open problem in the survey of Christensen, Khan, Pokutta and Tetali (Computer Science Review 24, 2017): "A poly(d) asymptotic approximation for the LP will give us a poly(d) asymptotic approximation for d-D GBP, a significant improvement over the current best ratio of 2^{O(d)} for d > 2." Caprara's harmonic-based algorithm with ratio $T_\infty^{d-1}$ (Math. Oper. Res. 33(1):203–215, 2008) remains the best known for $d\ge4$, while for $d=3$ Kar, Khan and Rau (ICALP 2025, LIPIcs 334, 104:1–104:20; arXiv:2503.08863v3, revised August 2026) improved the asymptotic ratio from $T_\infty^2+\varepsilon\approx2.86$ to $3T_\infty/2+\varepsilon\approx2.54$. Khan, Sharma and Sreenivas (arXiv:2106.13951) achieve $O(\log d)$ asymptotic ratios (specifically $2(1+\ln((d+4)/2))+\varepsilon$, alongside simpler $6(d+1)$ and $3(1+\ln(d+1)+\varepsilon)$ bounds) for 2D geometric plus $d$ vector dimensions. Ray and Sandeep (Information Processing Letters 189, March 2025, 106552; arXiv:2301.09272v3) prove that no polynomial-time $d^{1-\varepsilon}$-approximation exists unless $\mathsf P=\mathsf{NP}$ when $d$ is part of the input ($n$ items in $d=n$ dimensions); for fixed $d$, the best known hardness remains $1+1/2196$ (Chlebík and Chlebíková, 2009). Related entry: two-dimensional bin packing (CS-F-ALG-0023). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Approximation and online algorithms for multidimensional bin packing: A survey](https://www.csa.iisc.ac.in/~arindamkhan/papers/csrbinpacking.pdf)
- [Improved Approximation Algorithms for Three-Dimensional Bin Packing](https://arxiv.org/abs/2503.08863)
- [Improved Hardness of Approximation for Geometric Bin Packing](https://arxiv.org/abs/2301.09272)
- [Geometry Meets Vectors: Approximation Algorithms for Multidimensional Packing](https://arxiv.org/abs/2106.13951)
