# Eswarathasan–Levine Finiteness Conjecture for Harmonic Numbers

## Question

For any prime $p$, let $J_p = \{n \ge 1 : p \mid \mathrm{num}(H_n)\}$ be the set of positive integers $n$ such that $p$ divides the reduced numerator of the $n$-th harmonic number $H_n = \sum_{k=1}^n \frac{1}{k}$. Is the set $J_p$ finite for every prime $p$?

## Known

Conjectured by Eswarathasan and Levine (1991), who proved $J_2 = \emptyset$, $J_3 = \{2, 7, 22\}$, and $\{p-1, p^2-p, p^2-1\} \subseteq J_p$ for all primes $p \ge 5$. Boyd (1994) developed a $p$-adic branching heuristic predicting finiteness for all primes, and Carofiglio, Cherubini, and Gambini (2025) verified finiteness for all $p \le 16843$ with at most one exception, but the general conjecture remains open.

From the source abstract (arXiv:2503.15714):

> "We provide numerical evidence towards three conjectures on harmonic numbers by Eswarathasan--Levine and Boyd."

Formalized in Lean 4 (`Statement.lean`, adapted from Google DeepMind's `formal-conjectures` repository, indexed in `BoundlessResearch/Awesome-Open-Problem-Lists`).

## Sources

- [On Eswarathasan--Levine and Boyd's conjectures for harmonic numbers](https://arxiv.org/abs/2503.15714) (arXiv:2503.15714)
- [Google DeepMind Formal Conjectures (`FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean)
