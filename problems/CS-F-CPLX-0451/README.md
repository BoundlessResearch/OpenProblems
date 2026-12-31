# Subquadratic Time Algorithms for log-CircuitSAT

## Question

The problem **`log-CircuitSAT`** restricts Boolean circuit satisfiability (`CircuitSAT`) to bounded fan-in Boolean circuits with $m$ gates and $\lfloor \log_2 m \rfloor$ input bits, encoded over $\{0, 1, p\}$ with $\lfloor \log_2 m \rfloor$ placeholder symbols $p$ out front followed by binary gate descriptions of total input length $n = \Theta(m \log m)$. Working in the deterministic multitape Turing machine model $\mathsf{DTIME}(t(n))$ (with read/write access to all tapes, including the input tape), brute-force evaluation over all $2^{\lfloor \log_2 m \rfloor} \le m$ assignments places `log-CircuitSAT` in polynomial time ($\approx O(n^2)$).

**Open Problem (`LIPIcs.STACS.2022.55` / `arXiv:2008.06805v5`, Section 4.1):** *"Whether or not we can decide log-CircuitSAT in $O(n^{2-\varepsilon})$ time for some $\varepsilon > 0$ is an open problem."*

## Known

From the source abstract (arXiv:2008.06805):

> "We introduce techniques for proving superlinear conditional lower bounds for polynomial time problems."


- By brute-force evaluation over $m$ assignments on a multitape Turing machine, `log-CircuitSAT` is decidable in quadratic time; on a random-access machine (RAM), graph preprocessing yields an $O(n + m^2) = o(n^2)$ algorithm, contrasting with the multitape Turing machine model where random access is unavailable in sublinear overhead.
- Salamon and Wehar (`LIPIcs.STACS.2022.55` / `arXiv:2008.06805v5`, Theorems 21–22) proved via time-witness speed-up theorems that if `log-CircuitSAT` can be decided in essentially-linear time ($\mathsf{DTIME}(n^{1+\alpha})$ for all $\alpha > 0$), then the Exponential Time Hypothesis ($\mathsf{ETH}$) is false and $k$-Clique is decidable in essentially-linear time for every fixed $k$.
- No unconditional superlinear lower bound is known for `log-CircuitSAT` on multitape Turing machines, and no $O(n^{2-\varepsilon})$ algorithm is known for any $\varepsilon > 0$.

## Sources

- András Z. Salamon and Michael Wehar, "Superlinear Lower Bounds Based on ETH", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, LIPIcs Vol. 219, pp. 55:1–55:16, [doi:10.4230/LIPIcs.STACS.2022.55](https://doi.org/10.4230/LIPIcs.STACS.2022.55); full version [arXiv:2008.06805v5](https://arxiv.org/abs/2008.06805), Section 2 and Section 4.1.
