# Infinitude of Fibonacci Primes

## Question

Are there infinitely many Fibonacci primes — that is, infinitely many natural numbers $n$ that are both Fibonacci numbers ($n = F_m$ for some $m \in \mathbb{N}$) and prime?

## Known

Every prime index $p$ with $F_p$ prime gives a Fibonacci prime (and conversely, for $m > 4$, $F_m$ prime forces $m$ to be prime). While dozens of Fibonacci primes and probable primes have been found (with $F_{104911}$ among the largest proven primes and $F_{10367321}$ among probable primes), whether infinitely many Fibonacci primes exist remains open.

From the source abstract (arXiv:1406.5684):

> "In this paper, we study the diophantine equation ${{\sigma }_{2}}(n)-{{n}^{2}}=An+B$."

Formalized in Lean 4 (`Statement.lean`, adapted from Google DeepMind's `formal-conjectures` repository, indexed in `BoundlessResearch/Awesome-Open-Problem-Lists`).

## Sources

- [Perfect Numbers and Fibonacci Primes (II)](https://arxiv.org/abs/1406.5684) (arXiv:1406.5684)
- [Google DeepMind Formal Conjectures (`FormalConjectures/Wikipedia/FibonacciPrimes.lean`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FibonacciPrimes.lean)
