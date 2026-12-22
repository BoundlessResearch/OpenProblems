# Is intruder deduction decidable for convergent variable-lifting term rewriting systems?

## Question

Fix a finite first-order signature $\mathcal{F}$ of function symbols and a countably infinite set of names $\mathcal{N}$. A rewrite rule $\ell \to r$ over $\mathcal{F}$ is *variable-lifting* if $\ell = C[D[x]]$ and $r = C[x]$ for one-hole contexts $C[\circ]$ and $D[\circ]$ with $D[\circ] \neq \circ$ and a variable $x$ (where $C[\circ]$ and $D[\circ]$ may contain additional variables—possibly occurring non-linearly—and names). Every variable-lifting rule strictly decreases term size, so any finite variable-lifting term rewriting system (TRS) $R$ is terminating, and convergence of $R$ is equivalent to confluence.

An *attacker frame* is an expression $\varphi = \nu C_n.\,\sigma$ consisting of a finite set of restricted names $C_n \subset \mathcal{N}$ and a substitution $\sigma$ with finite domain $\operatorname{dom}(\varphi)$ mapping handles to ground terms. Given a finite convergent variable-lifting TRS $R$, a frame $\varphi = \nu C_n.\,\sigma$, and a ground target term $t$, the *intruder deduction* problem $\varphi \vdash_R t$ asks whether there exists a *recipe* $M$—a term built from symbols in $\mathcal{F}$, unrestricted names in $\mathcal{N} \setminus C_n$, and handles in $\operatorname{dom}(\varphi)$—such that $M\sigma$ is $R$-equivalent to $t$ ($M\sigma =_R t$). Is this intruder deduction problem decidable (both in the uniform setting where $(R, \varphi, t)$ is the input and in the non-uniform setting for each fixed convergent variable-lifting TRS $R$)?

## Known

Raja O. P. Damanik and Alwen Tiu ("Right Divisibility in Erasing Semi-Thue Systems: A Minimal View of Intruder Deduction", arXiv:2608.03274v2, August 2026; submitted to CSL 2027) prove that right divisibility is decidable for convergent suffix-erasing semi-Thue systems (corresponding to the unary-signature special case of variable-lifting TRSs), while proving in Theorem 6.16 that intruder deduction becomes undecidable already for a convergent $n=2$ simultaneous variable-lifting TRS (extended with a one-hole rule). In Section 6.2 (p. 13), they pose Open Question 6.4 verbatim: *"Is deduction decidable for convergent variable-lifting TRSs?"* (Immediately followed by Open Question 6.5 on relaxing convergence / suffix-erasing conditions.)

Cross-referenced with site entry CS-D-VER-0050 on related symbolic security / rewriting verification questions, which targets a distinct problem. No resolution was found in arXiv or web searches through December 2026.

## Sources

- [Right Divisibility in Erasing Semi-Thue Systems: A Minimal View of Intruder Deduction (arXiv:2608.03274)](https://arxiv.org/abs/2608.03274)
