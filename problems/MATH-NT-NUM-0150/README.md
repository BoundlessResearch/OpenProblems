# Infinitude of Fibonacci Primes

## Question

Are there infinitely many Fibonacci primes — that is, infinitely many natural numbers $n$ that are both Fibonacci numbers ($n = F_m$ for some $m \in \mathbb{N}$) and prime?

## Known

Every prime index $p$ with $F_p$ prime gives a Fibonacci prime (and conversely, for $m > 4$, $F_m$ prime forces $m$ to be prime). While dozens of Fibonacci primes and probable primes have been found (with $F_{104911}$ among the largest proven primes and $F_{10367321}$ among probable primes), whether infinitely many Fibonacci primes exist remains open.

From the source abstract (arXiv:1406.5684):

> "In this paper, we study the diophantine equation $\sigma_2(n)-n^2=An+B$. We prove that except for finitely many computable solutions, all the solutions to this equation with $(A,B)=(L_{2m},F_{2m}^{2}-1)$ are $n=F_{2k+1}F_{2k+2m+1}$, where both $F_{2k+1}$ and $F_{2k+2m+1}$ are Fibonacci primes."

Formalized in Lean 4 (`Statement.lean`, adapted from Google DeepMind's `formal-conjectures` repository, indexed in `BoundlessResearch/Awesome-Open-Problem-Lists`).

## Sources

- [Perfect Numbers and Fibonacci Primes (II)](https://arxiv.org/abs/1406.5684) (arXiv:1406.5684)
- [Google DeepMind Formal Conjectures (`FormalConjectures/Wikipedia/FibonacciPrimes.lean`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FibonacciPrimes.lean)
