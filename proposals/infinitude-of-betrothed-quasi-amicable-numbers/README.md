# Infinitude of Betrothed (Quasi-Amicable) Numbers

## Question

Two positive integers $(m, n)$ are called betrothed (or quasi-amicable) if $\sigma(m) = \sigma(n) = m + n + 1$, where $\sigma$ is the sum-of-divisors function. Are there infinitely many betrothed pairs $(m, n)$ with $m < n$?

## Known

The smallest betrothed pair is $(48, 75)$, followed by $(140, 195)$ and $(1050, 1925)$. All known betrothed pairs have opposite parity, and although millions of pairs have been computed, whether infinitely many betrothed pairs exist remains an open problem in elementary number theory.

From the source abstract (arXiv:2601.07444):

> "This paper presents a formalization of the theory of amicable numbers in the Lean~4 proof assistant."

Formalized in Lean 4 (`Statement.lean`, adapted from Google DeepMind's `formal-conjectures` repository, indexed in `BoundlessResearch/Awesome-Open-Problem-Lists`).

## Sources

- [Formalization of Amicable Numbers Theory](https://arxiv.org/abs/2601.07444) (arXiv:2601.07444)
- [Google DeepMind Formal Conjectures (`FormalConjectures/Wikipedia/BetrothedNumbers.lean`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/BetrothedNumbers.lean)
