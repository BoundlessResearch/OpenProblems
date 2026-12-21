# E. Tronci's conjecture — is every numeral system admitting a storage operator adequate in the pure untyped $\lambda$-calculus?

## Question

In the pure untyped $\lambda$-calculus, a numeral system is a sequence $d=(d_0,d_1,\dots)$ of pairwise distinct closed $\beta$-normal $\lambda$-terms admitting a closed successor $S_d$ (with $S_d\,d_n=_\beta d_{n+1}$) and a closed zero-test $Z_d$ (with $Z_d\,d_0=_\beta\mathbf{T}$ and $Z_d\,d_{n+1}=_\beta\mathbf{F}$). It is adequate if it also admits a closed predecessor $P_d$ with $P_d\,d_{n+1}=_\beta d_n$ for all $n$. A storage operator for $d$ is a closed term $O_d$ such that for every $n$ there is a closed $\tau_n=_\beta d_n$ with $(O_d\,\theta_n\,f)\succ(f\,\tau_n)$ under head reduction for every $\theta_n=_\beta d_n$ and fresh $f$. Is every numeral system that admits a storage operator adequate?

## Known

Karim Nour, "Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés" (arXiv:0905.0574, 2009), proves (Theorem 8) that every adequate numeral system admits a storage operator, and refutes Tronci's converse for numeral systems whose successor, zero-test and storage operator are typable in Girard's System F. For the pure untyped $\lambda$-calculus the English abstract states verbatim: "The E. Tronci's conjecture remains open in pure λ-calculus." By Barendregt's theorem adequacy is equivalent to $\lambda$-definability of all total recursive functions. Dropping injectivity or the storage-operator hypothesis admits non-adequate counterexamples, so every hypothesis is essential. The nearest site entry CS-D-LANG-0021 is a distinct programming-languages question. This is a niche, low-activity named conjecture. No resolution has appeared through December 2026.

## Sources

- [Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés](https://arxiv.org/abs/0905.0574)
