# Is there a polynomial-time $\mathrm{poly}(d)$ asymptotic approximation for $d$-dimensional geometric bin packing?

## Question

In $d$-dimensional geometric bin packing, $n$ axis-parallel boxes with rational side lengths in $(0,1]$ must be packed without rotation and without overlap into the fewest unit cubes $[0,1]^d$. Are there constants $C,r$ such that for every $d$ there is a polynomial-time algorithm that outputs a packing using at most $C\,d^r\,\mathrm{OPT}+c_d$ bins, where $c_d$ depends only on $d$?

## Known

Open problem in the survey of Christensen, Khan, Pokutta and Tetali (Computer Science Review 24, 2017): "A poly(d) asymptotic approximation for the LP will give us a poly(d) asymptotic approximation for d-D GBP, a significant improvement over the current best ratio of 2^{O(d)} for d > 2." Caprara's harmonic-based algorithm with ratio $T_\infty^{d-1}$ is still the best for $d\ge3$ (as recalled by Khan, Sharma and Sreenivas, arXiv:2106.13951, whose $O(d)$ ratios are for two geometric dimensions plus $d$ vector dimensions). Ray and Sandeep (arXiv:2301.09272v3, 2025) show that no polynomial-time $d^{1-\varepsilon}$ approximation exists unless P = NP. Related entry: two-dimensional bin packing (CS-F-ALG-0023). arXiv searches (title "geometric bin packing"; abstract "bin packing" with dimensional and asymptotic) and a web search in December 2026 found no resolution.

## Sources

- [Approximation and online algorithms for multidimensional bin packing: A survey](https://www.csa.iisc.ac.in/~arindamkhan/papers/csrbinpacking.pdf)
- [Improved Hardness of Approximation for Geometric Bin Packing](https://arxiv.org/abs/2301.09272)
- [Geometry Meets Vectors: Approximation Algorithms for Multidimensional Packing](https://arxiv.org/abs/2106.13951)
