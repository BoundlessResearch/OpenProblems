# Dickson's Conjecture on Simultaneous Prime Values of Linear Forms

## Question

Given any finite collection of linear forms $a_1 n + b_1, \dots, a_k n + b_k$ with integers $a_i \ge 1$ and $b_i \in \mathbb{Z}$ having no fixed prime divisor (i.e., for every prime $p$ there exists $n \in \mathbb{N}$ such that $p \nmid \prod_{i=1}^k (a_i n + b_i)$), do there exist infinitely many natural numbers $n$ such that all $a_i n + b_i$ are simultaneously prime?

## Known

Formulated by Leonard Eugene Dickson (1904), Dickson's conjecture generalizes Dirichlet's theorem on primes in arithmetic progressions ($k = 1$), the twin prime conjecture ($n, n+2$), and the infinitude of Sophie Germain primes ($n, 2n+1$). The conjecture remains open for every $k \ge 2$, despite major breakthroughs on bounded prime gaps by Zhang, Maynard, and Tao.

From the source abstract (arXiv:0906.3850):

> "In 1904, Dickson [5] stated a very important conjecture."

Formalized in Lean 4 (`Statement.lean`, adapted from Google DeepMind's `formal-conjectures` repository, indexed in `BoundlessResearch/Awesome-Open-Problem-Lists`).

## Sources

- [Notes on Dickson's Conjecture](https://arxiv.org/abs/0906.3850) (arXiv:0906.3850)
- [Google DeepMind Formal Conjectures (`FormalConjectures/Wikipedia/Dickson.lean`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Dickson.lean)
