# Must a primitive non-deficient number have a prime-power component below twice its radical?

## Question

Let $N$ be a primitive non-deficient number: $\sigma(N)\ge2N$ (where $\sigma$ is the sum of divisors) and every proper divisor $d\mid N$ is deficient ($\sigma(d)<2d$). Write $N=p_1^{a_1}\cdots p_k^{a_k}$ with distinct primes $p_i$ and $\mathrm{rad}(N)=p_1p_2\cdots p_k$. Is it true that for every such $N$ there is an index $i$ with $p_i^{a_i+1}<2\,\mathrm{rad}(N)$?

## Known

Joshua Zelinsky ("Must a Primitive Non-Deficient Number Always Have a Small Component?", *Journal of Integer Sequences*, Vol. 29 (2026), Article 26.4.3, published July 3, 2026; earlier preprint *"Must a primitive non-deficient number have a component not much larger than its radical?"*, `arXiv:2005.12115`) proves that some index $i$ always satisfies $p_i^{a_i+1}<2k\,\mathrm{rad}(N)$ and states Conjecture 1: *"We conjecture that in fact one can always find an i such that $p_i^{a_i+1}<2p_1p_2p_3\cdots p_k$."*

Zelinsky resolves the even case completely in **Proposition 6**: every even primitive non-deficient number $N$ with $2^a \parallel N$ satisfies $2^{a+1} < \mathrm{rad}(N) < 2\,\mathrm{rad}(N)$. Combined with Lemma 3 ($k \ge 3$ for odd $N$) and Lemma 4 (odd $N$ with $k = 3$ or $k = 4$), the conjecture holds trivially for squarefree $N$ and remains open strictly for **odd primitive non-deficient numbers with $k \ge 5$**. Right beneath Conjecture 1, Zelinsky notes that the factor $2$ cannot be removed: $n = 4164647056479 = 3^7 \cdot 7^4 \cdot 13^3 \cdot 19^2$ has $\mathrm{rad}(n) = 5187$ and $\min_i p_i^{a_i+1} = 3^8 = 6561 > \mathrm{rad}(n)$ (while $< 2\,\mathrm{rad}(n) = 10374$). arXiv and web searches in December 2026 found no proof of the remaining odd $k \ge 5$ case.

## Sources

- [Must a Primitive Non-Deficient Number Always Have a Small Component? (Journal of Integer Sequences, Vol. 29, 2026, Article 26.4.3)](https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.html)
- [Must a primitive non-deficient number have a component not much larger than its radical? (arXiv:2005.12115)](https://arxiv.org/abs/2005.12115)
