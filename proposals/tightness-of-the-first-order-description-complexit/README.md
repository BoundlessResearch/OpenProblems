# Tightness of the First-Order Description Complexity Upper Bound for Unary Structures

## Question

Let $\tau = \{P_1, \dots, P_k\}$ be a finite monadic relational vocabulary and let $M$ be a finite $\tau$-structure of domain size $n \ge 1$. Write $C(M)$ for the first-order description complexity of $M$: the minimum size (total number of atomic formulas $x = y$, $x \neq y$, $P(x)$, $\neg P(x)$, conjunctions, disjunctions, and quantifiers in negation normal form) of an $\mathrm{FO}[\tau]$-sentence $\varphi$ defining $M$ up to isomorphism among $\tau$-structures of size $n$. Let $\pi_1, \dots, \pi_\ell$ be the $\tau$-types realized in $M$, ordered so that $|\pi_1| \le \dots \le |\pi_\ell|$ (where $|\pi_i|$ is the number of points in $M$ realizing $\pi_i$), and let $c_\tau := 15|\tau| 2^{|\tau|}$.

By Theorem 1 of Jaakkola, Kuusisto, and Vilander (CSL 2025), $C(M) \le \min(3|\pi_\ell| + c_\tau, 6|\pi_{\ell-1}| + c_\tau)$ whenever $\ell \ge 2$ (and $C(M) \le c_\tau$ for $\ell = 1$). Is this upper bound tight up to the vocabulary-dependent additive constant $c_\tau$ (i.e., up to $O_\tau(1)$), matching $\min(3|\pi_\ell|, 6|\pi_{\ell-1}|) - O_\tau(1) \le C(M)$ and eliminating the worst-case factor-of-2 gap?

## Known

- **Linear-size upper bound (CSL 2025, Theorem 1):** Replacing the naive quadratic defining formula, Jaakkola, Kuusisto, and Vilander construct two succinct $\mathrm{FO}[\tau]$-definitions showing $C(M) \le \min(3|\pi_\ell| + c_\tau, 6|\pi_{\ell-1}| + c_\tau)$, where $c_\tau = 15|\tau|2^{|\tau|}$.
- **Formula-size-game lower bound (CSL 2025, Theorem 8):** Using prenex first-order formula-size games (Theorem 5), for every $\tau$-structure $M$ with $\ell \ge 2$ realized types, $C(M) \ge 3|\pi_{\ell-1}| - 3$.
- **Factor-of-2 gap:** Note that $\min(3|\pi_\ell|, 6|\pi_{\ell-1}|) \le 6|\pi_{\ell-1}| = 2 \cdot 3|\pi_{\ell-1}|$, so for every single structure $M$ the upper and lower bounds differ by at most a factor of $2$ (up to $c_\tau$), and for random $\tau$-structures they match asymptotically, yielding $\mathbb{E}_n[C] \sim \frac{3n}{2^{|\tau|}}$ (Theorem 12). However, for adversarial / middling-entropy type distributions (where $|\pi_\ell|$ and $2|\pi_{\ell-1}|$ are large relative to $|\pi_{\ell-1}|$), closing the factor-of-2 gap between $3|\pi_{\ell-1}| - 3$ and $\min(3|\pi_\ell|, 6|\pi_{\ell-1}|) + c_\tau$ remains open.
- **Lean 4 formalization note:** Staged prose-only; Batch `Domain4_SoftwarePL.lean` left `descLen` and `thm1UpperNum`/`thm1UpperDen` as unconstrained structure fields and placed the additive slack on the opposite side, and a faithful formalization requires encoding negation-normal-form $\mathrm{FO}[\tau]$ syntax/semantics, capture-avoiding variable assignment, finite-model isomorphism definability, and resolving whether "up to the constant $c_\tau$" denotes literal slack $c_\tau$ or $O_\tau(1)$.

## Sources

- Reijo Jaakkola, Antti Kuusisto, and Miikka Vilander, *Description Complexity of Unary Structures in First-Order Logic with Links to Entropy*, 33rd EACSL Annual Conference on Computer Science Logic (CSL 2025), LIPIcs Vol. 326, Article 17, pp. 17:1–17:20, Theorems 1, 5, 8, 12 & Section 6: https://drops.dagstuhl.de/storage/00lipics/lipics-vol326-csl2025/LIPIcs.CSL.2025.17/LIPIcs.CSL.2025.17.pdf
- ArXiv preprint: https://arxiv.org/abs/2406.02108
- Reijo Jaakkola, Antti Kuusisto, and Miikka Vilander, *Relating description complexity to entropy*, STACS 2023, LIPIcs Vol. 254, Article 38, pp. 38:1–38:18: https://doi.org/10.4230/LIPIcs.STACS.2023.38
