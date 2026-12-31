# Uniqueness of Descartes's Odd Spoof Perfect Number

## Question

An odd integer $n = m w$ is a Descartes number if $w > 1$ is composite, $\gcd(m, w) = 1$, and $\sigma(m)(w + 1) = 2 m w$ (i.e., $n$ would be an odd perfect number if $w$ were prime). Is Descartes's 1638 example $198{,}585{,}576{,}189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021$ the unique Descartes number?

## Known

René Descartes discovered $198{,}585{,}576{,}189$ in 1638 (with composite factor $w = 22021 = 19^2 \cdot 61$). Banks, Güloğlu, Nevans, and Saidak (2008) showed that any other cube-free Descartes number not divisible by 3 must exceed $10^{12}$ in its spoof factor and have at least seven distinct prime factors; Tóth (2025) studied odd spoof multiperfect generalizations, while uniqueness of Descartes's number remains open.

From the source abstract (arXiv:2502.16954):

> "We generalize the definition of spoof perfect numbers to multiperfect numbers and study their characteristics."

Formalized in Lean 4 (`Statement.lean`, adapted from Google DeepMind's `formal-conjectures` repository, indexed in `BoundlessResearch/Awesome-Open-Problem-Lists`).

## Sources

- [Odd Spoof Multiperfect Numbers](https://arxiv.org/abs/2502.16954) (arXiv:2502.16954)
- [Google DeepMind Formal Conjectures (`FormalConjectures/Wikipedia/DescartesNumber.lean`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/DescartesNumber.lean)
