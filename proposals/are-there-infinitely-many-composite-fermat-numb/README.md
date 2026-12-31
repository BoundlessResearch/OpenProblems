# Are There Infinitely Many Composite Fermat Numbers?

## Question

For each non-negative integer $k \ge 0$, the $k$-th **Fermat number** is defined by
$$F_k = 2^{2^k} + 1.$$
Are there infinitely many composite Fermat numbers—equivalently, for every natural number $N$, does there exist a composite Fermat number $F_k > N$?

**Open Problem (`arXiv:1710.05873v1`, Section 4.16, Problem "Big Fermat numbers"):**
- *Context sentence:* *"For now it is known that all Fermat numbers, where $k = 5, \dots, 32$, are composite and there is the hypothesis that every Fermat number $F_k$, where $k \geqslant 5$ is composite."*
- *Verbatim question:* *"Could you prove that for any big number $N$ there exists a composite Fermat number $F_k$ such that $F_k > N$?"*

The standalone Core Lean 4 formalization [`SC1612_InfinitelyManyCompositeFermatNumbers`](../../Boundless/Problems/Curated/SC1612.lean) defines [`fermatNumber`](../../Boundless/Problems/Curated/SC1612.lean) and [`IsComposite`](../../Boundless/Problems/Curated/SC1612.lean), proves equivalence with index-unbounded compositeness (`∀ M, ∃ k > M, IsComposite (fermatNumber k)`), and checks Euler's composite witness $F_5 = 641 \cdot 6700417$.

## Known

From the source abstract (arXiv:1710.05873):

> "The mathematical problems and their solutions of the Third International Students' Olympiad in Cryptography NSUCRYPTO'2016 are presented."


- **Primality and known composite range:** Only $F_0 = 3$, $F_1 = 5$, $F_2 = 17$, $F_3 = 257$, and $F_4 = 65537$ are known to be prime. Leonhard Euler (1732) refuted Fermat's conjecture by proving $F_5 = 2^{32} + 1 = 4294967297 = 641 \cdot 6700417$ is composite (note: `arXiv:1710.05873v1` Section 4.16 prints `4 284 967 297` as a typographical digit slip). Édouard Lucas (1878) proved that every prime factor of $F_k$ ($k \ge 2$) has the form $m \cdot 2^{k+2} + 1$.
- **Computational status through 2026:** Every Fermat number for $5 \le k \le 32$ is known to be composite (complete factorizations are known for $0 \le k \le 11$, while $F_{20}$ and $F_{24}$ have no known prime factors). Overall, as of December 2025–2026, $330$ Fermat numbers and $375$ prime factors are known, with largest known composite Fermat number $F_{18233954}$ divisible by $7 \cdot 2^{18233956} + 1$ (Propper, Reynolds, Penné, and Fougeron, Oct 2020; ProthSearch continues discovering new factors such as $F_{5798447}$ and $F_{3135}$ in 2025).
- **NSUCRYPTO-2016 and recent literature:** The problem remains marked `Unsolved` on the official NSUCRYPTO unsolved-problems registry (`nsucrypto.nsu.ru/unsolved-problems/`). Section 5.16 of `arXiv:1710.05873v1` notes that Alisa Pankova attempted to derive a larger composite $F_n$ from an arbitrarily large prime $F_k$ (to rule out all sufficiently large $F_k$ being prime), though the proof contained an error. Subsequent work (`arXiv:2204.08302v4` / *Symmetry* 2023 on topological minimality of matrix groups; Arnaud Mayeux, `arXiv:2608.08643v2` Dec 2026) explicitly confirms that it remains open whether infinitely many Fermat numbers are composite.
- **Distinction from `MATH-NT-NUM-0040` and `a related open problem`:** Proving that every $F_k$ with $k \ge 5$ is composite (`MATH-NT-NUM-0040`, `FermatPrimeBeyondF4.Goal`) or proving Mayeux's Supernatural Primes Conjecture (`a related open problem`) would imply infinitely many composite Fermat numbers, but the converse does not hold: even if additional Fermat primes (or infinitely many Fermat primes, Eisenstein 1844) existed, whether infinitely many Fermat numbers are composite would remain open.

## Sources

- N. Tokareva, A. Gorodilova, S. Agievich, V. Idrisova, N. Kolomeec, A. Kutsenko, A. Oblaukhov, and G. Shushuev, "Mathematical methods in solutions of the problems from the Third International Students' Olympiad in Cryptography", [arXiv:1710.05873v1](https://arxiv.org/abs/1710.05873) [cs.CR], Oct 16, 2017, Section 4.16 & Section 5.16.
- NSUCRYPTO, [Unsolved problems](https://nsucrypto.nsu.ru/unsolved-problems/) ("Big Fermat numbers", 2016, status: Unsolved).
- Michal Křížek, Florian Luca, and Lawrence Somer, *17 Lectures on Fermat Numbers: From Number Theory to Geometry*, CMS Books in Mathematics 9, Springer-Verlag, New York, 2001 ([DOI:10.1007/978-0-387-21850-2](https://link.springer.com/book/10.1007/978-0-387-21850-2)).
- [Minimality conditions equivalent to the finitude of Fermat and Mersenne primes](https://arxiv.org/abs/2204.08302), *Symmetry* 15(6):540 (2023); `arXiv:2204.08302v4`.
- Arnaud Mayeux, "Can a natural function take only prime values? The supernatural primes conjecture", [arXiv:2608.08643v2](https://arxiv.org/abs/2608.08643) [cs.LO], Dec 9, 2026 (Section 2, Example 2.5).
