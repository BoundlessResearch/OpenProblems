# Linear-Time O(n) Algorithm for the Longest Common Circular Factor (LCCF) Problem

## Question

Given two strings $S$ and $T$ of length at most $n$ over an integer alphabet (of size polynomial in $n$, in the word-RAM model), the **Longest Common Circular Factor (LCCF)** problem asks for a longest factor $F = UV$ of $S$ whose cyclic shift $F' = VU$ occurs as a factor of $T$.

Can the Longest Common Circular Factor problem be solved in linear $O(n)$ time (matching the classical $O(n)$ complexity of the ordinary Longest Common Factor problem)?

## Known

From the source abstract (arXiv:1901.11305):

> "We introduce the Longest Common Circular Factor (LCCF) problem in which, given strings $S$ and $T$ of length $n$, we are to compute the longest factor of $S$ whose cyclic shift occurs as a factor of $T$."


- **Quasi-linear $O(n \log^4 n)$ algorithm (Alzamel et al., CPM 2019, Theorem 1; *Theoretical Computer Science* Apr. 2026):** Alzamel, Crochemore, Iliopoulos, Kociumaka, Radoszewski, Rytter, Straszyński, Waleń, and Zuba reduce LCCF to internal pattern matching and compatible 4D rectangle intersections over powers-of-two factor decompositions, solving LCCF in $O(n \log^4 n)$ time and $O(n \log^2 n)$ space (originally $O(n \log^5 n)$ time in `arXiv:1901.11305v1`), improving upon the naive $O(n^2 \log n)$-time baseline. Their April 2026 journal publication in *Theoretical Computer Science* (Article 115955) remains quasi-linear-time, and no $O(n)$-time algorithm (or $\omega(n)$ conditional lower bound) is known.
- **Comparison with exact LCF and circular pattern matching:** Both the ordinary Longest Common Factor (LCF) of two strings of length $n$ (a 2-approximation to LCCF) and circular pattern matching (searching all cyclic shifts of a fixed pattern in a text) admit $O(n)$-time solutions via suffix trees over integer alphabets (Farach 1997 / Farach-Colton, Ferragina, and Muthukrishnan, *JACM* 2000).
- **Lean 4 formalization note:** Staged prose-only; the supplied the mathematical statement (`db1117_lccf_linear_time_open`) relies on an unverified external `WordRAM` module, defines `isCircularFactor` by rotating the entire string $S$ rather than matching cyclic shifts $UV$ and $VU$ of factors of $S$ and $T$, and the batch `README.md` omits 8 of the 9 authors.

## Sources

- Mai Alzamel, Maxime Crochemore, Costas S. Iliopoulos, Tomasz Kociumaka, Jakub Radoszewski, Wojciech Rytter, Juliusz Straszyński, Tomasz Waleń, and Wiktor Zuba, *Quasi-Linear-Time Algorithm for Longest Common Circular Factor*, 30th Annual Symposium on Combinatorial Pattern Matching (CPM 2019), LIPIcs Vol. 128, Article 25, pp. 25:1--25:14, DOI [`10.4230/LIPIcs.CPM.2019.25`](https://doi.org/10.4230/LIPIcs.CPM.2019.25), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol128-cpm2019/LIPIcs.CPM.2019.25/LIPIcs.CPM.2019.25.pdf), [`arXiv:1901.11305v1`](https://arxiv.org/abs/1901.11305).
- Mai Alzamel, Maxime Crochemore, Costas S. Iliopoulos, Tomasz Kociumaka, Jakub Radoszewski, Wojciech Rytter, Juliusz Straszyński, Tomasz Waleń, and Wiktor Zuba, *Quasi-Linear-Time Algorithm for a Longest Common Circular Factor*, *Theoretical Computer Science* (Apr. 7, 2026), Article 115955, DOI [`10.1016/j.tcs.2026.115955`](https://doi.org/10.1016/j.tcs.2026.115955).
