# Smale's 7th Problem: Polynomial-Time Near-Minimal Logarithmic Energy Points on $S^2$

## Question

For $N$ points $x_1, \dots, x_N$ on the unit 2-sphere $S^2 \subset \mathbb{R}^3$, let the logarithmic energy be $V_N(x_1, \dots, x_N) = \sum_{1 \le i < j \le N} \log \frac{1}{\|x_i - x_j\|}$ and let $V_N^* = \min_{x_1, \dots, x_N \in S^2} V_N(x_1, \dots, x_N)$. Does there exist a deterministic algorithm that, given $N \ge 2$, outputs points $x_1, \dots, x_N \in S^2$ in time polynomial in $N$ such that
$$V_N(x_1, \dots, x_N) - V_N^* \le c \log N$$
for a universal constant $c > 0$ independent of $N$?

## Known

Formulated by Steve Smale as Problem 7 of his 1998 list of mathematical problems for the 21st century (motivated by Shub–Smale conditioning of polynomial systems), the asymptotic expansion of the minimum logarithmic energy is known up to the $O(N)$ term (Bétermin–Sandier, Brauchart–Hardin–Saff): $V_N^* = \frac{1}{4} \log(4/e) N^2 - \frac{1}{4} N \log N + C_{\log} N + o(N)$. While explicit constructions achieve $O(N)$ excess energy, no deterministic polynomial-time algorithm is known to achieve $O(\log N)$ excess over $V_N^*$.

From the source abstract (arXiv:1307.2834):

> "Smale&#39;s 7-th problem concerns N-point configurations on the 2-dim sphere which minimize the logarithmic pair-energy V_0(r) = -ln r averaged over the pairs in a configuration; here, r is the chordal distance between the points forming a pair."

Indexed in `BoundlessResearch/Awesome-Open-Problem-Lists` under **Smale's 18 Problems (Problem 7)**.

## Sources

- [&#34;Magic&#34; numbers in Smale&#39;s 7th problem](https://arxiv.org/abs/1307.2834) (arXiv:1307.2834)
- [Smale's 18 Problems (Problem 7)](https://en.wikipedia.org/wiki/Smale%27s_problems)
