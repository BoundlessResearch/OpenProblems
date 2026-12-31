# Fortune's Conjecture: Every Fortunate Number Is Prime

## Question

For each $n \ge 0$, let $p_{n+1}\# = \prod_{i=1}^{n+1} p_i$ be the $(n+1)$-st primorial and let the $(n+1)$-st Fortunate number $F_{n+1}$ be the smallest integer $m > 1$ such that $p_{n+1}\# + m$ is prime. Is every Fortunate number $F_{n+1}$ prime?

## Known

Conjectured by Reo F. Fortune (published in Martin Gardner's 1980 column and studied by Golomb in 1981; OEIS A005235), the first 4,600 Fortunate numbers have been verified to be prime (as of August 2026). If $F_{n+1} < p_{n+2}^2$ then $F_{n+1}$ must be prime, so the strong form of Cramér's conjecture implies Fortune's conjecture for all sufficiently large $n$, but an unconditional proof remains open.

From the source abstract (arXiv:1202.3670):

> "{\bf In the fourth extended version of this article, we provide a comprehensive historical survey of 200 different proofs of famous Euclid's theorem on the infinitude of prime numbers (300 {\small B.C.}--2022)}."

Formalized in Lean 4 (`Statement.lean`, adapted from Google DeepMind's `formal-conjectures` repository, indexed in `BoundlessResearch/Awesome-Open-Problem-Lists`).

## Sources

- [Euclid's theorem on the infinitude of primes: a historical survey of its proofs (300 B.C.--2022) and another new proof](https://arxiv.org/abs/1202.3670) (arXiv:1202.3670)
- [Google DeepMind Formal Conjectures (`FormalConjectures/Wikipedia/FortuneConjecture.lean`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FortuneConjecture.lean)
