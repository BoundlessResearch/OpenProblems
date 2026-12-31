# Non-Vanishing of L(1, f) for Erdős Functions (Erdős–Livingston Conjecture)

## Question

Let $q \ge 2$ be a positive integer and let $f : \mathbb{N} \to \{-1, 0, 1\}$ be an arithmetical function that is periodic with period $q$ and satisfies
$$f(n) = \begin{cases} \pm 1 & \text{if } q \nmid n, \\ 0 & \text{if } q \mid n. \end{cases}$$
The associated $L$-series at $s = 1$,
$$L(1, f) = \sum_{n=1}^{\infty} \frac{f(n)}{n},$$
converges (conditionally, in the sense of partial sums $\sum_{n=1}^{N} f(n)/n$) if and only if $\sum_{a=1}^{q} f(a) = 0$ (which forces $q \ge 3$ to be odd). Such functions are known as *Erdős functions modulo $q$*.

Conjectured by P. Erdős in written correspondence with A. Livingston (see Livingston 1965; Pathak, `arXiv:1909.03972`, Section 1, Conjecture 1): is it true that for every integer $q \ge 2$ and every Erdős function $f$ modulo $q$ for which the series $\sum_{n=1}^{\infty} f(n)/n$ converges,
$$L(1, f) = \sum_{n=1}^{\infty} \frac{f(n)}{n} \neq 0 \, ?$$

## Known

From the source abstract (arXiv:1909.03972):

> "Livingston, Erdős conjectured that for any arithmetical function $f$, periodic with period $q$, taking values in $\{-1,1\}$ when $q \nmid n$ and $f(n)=0$ when $q \mid n$, the series $\sum_{n=1}^{\infty} f(n)/n$ does not vanish."


- **Early solved cases**: A theorem of Baker, Birch, and Wirsing (1973) resolves the conjecture whenever $q$ is prime. T. Okada (1982) proved that $L(1, f) \neq 0$ whenever $q < 2\varphi(q) + 1$, where $\varphi$ denotes Euler's totient function. M. Ram Murty and N. Saradha (2010) proved the conjecture for all moduli $q \equiv 3 \pmod 4$.
- **Remaining open regime**: Taken together, these results leave open moduli $q \equiv 1 \pmod 4$ with $2\varphi(q) + 1 \le q$ (Pathak 2019 notes the problem remains open for $q \equiv 1 \pmod 4$ or $2\varphi(q) + 1 \le q$).
- **Density and probabilistic results**: T. Chatterjee and M. Ram Murty (`arXiv:1501.04185`, *Pacific J. Math.* 2015) showed that the conjecture holds for at least $82\%$ of integers $q \equiv 1 \pmod 4$. Siddhi Pathak (`arXiv:1909.03972v1`, *Int. J. Number Theory* 15(7), 2019, 1449–1462) computed the characteristic function of the limiting distribution of $L(k, f)$ and proved that Erdős's conjecture holds with "probability" one (natural density $1$ across odd integers $q \ge 3$).
- **Status through December 2026**: Subsequent work by Bharadwaj and Pathak (*J. Number Theory*, 2022) and later seminar reports by Bharadwaj, Man, and Murty (2025–2026) have extended non-vanishing to non-square moduli, while the full Erdős–Livingston conjecture—including the perfect-square moduli $q = m^2 \equiv 1 \pmod 4$ with $2\varphi(q) + 1 \le q$—remains open. Searches across arXiv and number-theory literature through December 2026 confirm no general resolution.

## Sources

- Siddhi Pathak, *Distribution and Non-vanishing of special values of $L$-series attached to Erdős functions*, [`arXiv:1909.03972v1`](https://arxiv.org/abs/1909.03972) (*Int. J. Number Theory* 15(7), 2019, 1449–1462; Abstract and Section 1, Conjecture 1).
- Siddhi Pathak, *On a conjecture of Livingston*, [`arXiv:1808.09944v1`](https://arxiv.org/abs/1808.09944) (August 2018).
- T. Chatterjee and M. Ram Murty, *On a conjecture of Erdős and certain Dirichlet series*, [`arXiv:1501.04185`](https://arxiv.org/abs/1501.04185) (*Pacific J. Math.* 275(1), 2015, 103–113).
