# Is intruder deduction decidable for convergent variable-lifting term rewriting systems?

## Question

A rewrite rule $\ell\to r$ is variable-lifting when $\ell=C[D[x]]$ and $r=C[x]$ for one-hole contexts $C,D$ with $D\neq\circ$ and a variable $x$; such rules strictly reduce term size, so a variable-lifting TRS always terminates and convergence reduces to confluence. Given a convergent variable-lifting TRS $R$, an attacker frame $\varphi$ (restricted names plus a ground handle substitution) and a ground target term $t$, intruder deduction $\varphi\vdash_R t$ asks whether there is a recipe $M$ (built without restricted names and with variables in the domain of $\varphi$) such that $M\sigma$ is $R$-equivalent to $t$. Is this problem decidable?

## Known

Raja O. P. Damanik and Alwen Tiu, "Right Divisibility in Erasing Semi-Thue Systems" (A Minimal View of Intruder Deduction; arXiv:2608.03274v2, August 2026), prove right divisibility decidable for convergent suffix-erasing semi-Thue systems (the unary-signature case of variable-lifting TRSs) and show intruder deduction already undecidable for convergent simultaneous variable-lifting TRSs (two or more holes). They pose Open Question 6.4 verbatim, asking "Is deduction decidable for convergent variable-lifting TRSs?" No resolution was found. The OpenAI release and the Valency list do not claim it.

## Sources

- [Right Divisibility in Erasing Semi-Thue Systems: A Minimal View of Intruder Deduction](https://arxiv.org/abs/2608.03274)
