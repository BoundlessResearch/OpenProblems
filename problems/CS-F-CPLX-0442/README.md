# Adaptive Polynomial-Time Turing Reductions with $\mathrm{poly}(L)$ Queries from Collision Avoidance to Range Avoidance

## Question

Let $\mathrm{Avoid}$ be the total search problem that, given a circuit $C : \{0,1\}^n \to \{0,1\}^{n+1}$, asks for a string $y \in \{0,1\}^{n+1}$ not in the range of $C$. Let $\mathrm{CollisionAvoid}$ be the total search problem that, given a length-preserving circuit $C : \{0,1\}^n \to \{0,1\}^n$, asks to output either $(\mathrm{NON\text{-}IMAGE}, y)$ where $y \in \{0,1\}^n \setminus \mathrm{Range}(C)$, or $(\mathrm{NON\text{-}COLLISION}, x)$ where $x \in \{0,1\}^n$ has no colliding preimage ($C(x') \neq C(x)$ for all $x' \neq x$).

**Open Problem (`arXiv:2612.15900v1`, Section 1 fn. 1 & p. 4):** Does there exist a polynomial-time adaptive Turing reduction from $\mathrm{CollisionAvoid}$ to $\mathrm{Avoid}$ making $\mathrm{poly}(L)$ adaptive queries on input circuits of description length $L$?

## Known

From the source abstract (arXiv:2612.15900):

> "The collision avoidance problem (CollisionAvoid), introduced by Chung et al."


- Li and Yang (`arXiv:2612.15900v1`, Dec 2026) proved that $\mathrm{Avoid}$, $\mathrm{CollisionAvoid}$, and $\kappa\text{-}\mathrm{Avoid}$ for $\kappa = O(\log n)$ are all equivalent under $1$-query $\mathrm{FP}^{\mathrm{NP}}$ reductions (via explicit high-rate $t$-source zero-error dispersers and pairwise-independent hashing), and also showed that $\mathrm{prP}^{\mathrm{Avoid}[O(\log n)]} \subseteq \mathrm{prBPP}$.
- Using this derandomized $k$-query simulation ($\mathrm{prP}^{\kappa\text{-}\mathrm{Avoid}[k]} \subseteq \mathrm{prBPTIME}[2^{O(k)} n^{O(1)}]$), they ruled out polynomial-time adaptive reductions from $\mathrm{CollisionAvoid}$ to $\kappa\text{-}\mathrm{Avoid}$ (and in particular $\mathrm{Avoid}$) making at most $L^{\varepsilon}$ adaptive queries for a constant $\varepsilon > 0$, assuming either subexponential Quadratic Residuosity ($\mathrm{QR}$) or subexponential Decisional Diffie-Hellman ($\mathrm{DDH}$) plus a standard safe-prime density conjecture.
- While this rules out all polynomial-time mapping reductions and $L^{\varepsilon}$-query adaptive Turing reductions under standard assumptions, the existence of an adaptive $\mathrm{FP}$ Turing reduction making $\mathrm{poly}(L)$ queries remains open.

## Sources

- Jiatu Li and Tianqi Yang, "Generalized Range Avoidance, Collision Avoidance, and Reductions", [arXiv:2612.15900v1](https://arxiv.org/abs/2612.15900), Dec 2026, Section 1 (Footnote 1 and Figure 1) and Section 2.
