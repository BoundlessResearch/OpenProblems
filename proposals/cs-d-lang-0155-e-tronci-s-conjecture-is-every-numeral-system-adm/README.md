# E. Tronci's conjecture — is every numeral system admitting a storage operator adequate in the pure untyped $\lambda$-calculus?

## Question

In the pure untyped $\lambda$-calculus, a numeral system is a sequence $d=(d_0,d_1,\dots)$ of pairwise distinct closed $\beta$-normal $\lambda$-terms admitting a closed successor $S_d$ (with $S_d\,d_n=_\beta d_{n+1}$) and a closed zero-test $Z_d$ (with $Z_d\,d_0=_\beta\mathbf{T}$ and $Z_d\,d_{n+1}=_\beta\mathbf{F}$). It is adequate if it also admits a closed predecessor $P_d$ with $P_d\,d_{n+1}=_\beta d_n$ for all $n$. A (proper) storage operator for $d$ is a closed term $O_d$ such that for every $n$ there is a closed $\tau_n=_\beta d_n$ with $(O_d\,\theta_n\,f)\succ(f\,\tau_n)$ under head reduction for every $\theta_n=_\beta d_n$ and fresh $f$. (`Statement.lean` formalizes $\beta$-normal numeral systems via `BetaNF` and proper storage operators with closed $\tau_n$ via `HasStorageOperator`.) Is every numeral system that admits a storage operator adequate?

## Known

Karim Nour, "Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés" (*RAIRO — Theoretical Informatics and Applications* / *Informatique Théorique et Applications*, Vol. 31, No. 6, pp. 539–558, 1997/1998; HAL `hal-00381049`; uploaded to arXiv on 5 May 2009 as arXiv:0905.0574), studies E. Tronci's conjecture that every numeral system admitting a storage operator is adequate. The English abstract states verbatim: *"This paper gives a negative answer to this conjecture for the numeral systems typable in the J.-Y. Girard type system F. The E. Tronci's conjecture remains open in pure $\lambda$-calculus."*

By Barendregt's theorem (H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, North-Holland, 1984), adequacy is equivalent to $\lambda$-definability of all total recursive functions. Without the storage-operator hypothesis, non-adequate numeral systems exist: Karim Nour constructed explicit examples of non-adequate numeral systems (with $S_d$ and $Z_d$ but no $P_d$) in *"An example of a non adequate numeral system"* (*C. R. Acad. Sci. Paris* 323(I), 1996, pp. 439–442, arXiv:0905.0551) and *"A conjecture on numeral systems"* (*Notre Dame J. Formal Logic* 38(2), 1997, pp. 270–275, arXiv:0905.0755, Theorem 3, establishing mutual independence of successor, predecessor, and zero-test). The nearest site entry CS-D-LANG-0021 is a distinct programming-languages question. This is a niche, low-activity named conjecture; no resolution has appeared through December 2026.

## Sources

- [Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés (RAIRO 31(6), 1997/1998)](https://arxiv.org/abs/0905.0574)
- [An example of a non adequate numeral system (C. R. Acad. Sci. Paris 323(I), 1996, arXiv:0905.0551)](https://arxiv.org/abs/0905.0551)
- [A conjecture on numeral systems (Notre Dame J. Formal Logic 38(2), 1997, arXiv:0905.0755)](https://arxiv.org/abs/0905.0755)
- H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, North-Holland, 1984.
