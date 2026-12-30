# Polynomial-State Population Protocols for Quantified Presburger Arithmetic

## Question

Every predicate definable in first-order Presburger arithmetic (`PA`, i.e., $\mathrm{FO}(\mathbb{N}, +)$) can be computed stably by a leaderless population protocol, and by quantifier elimination (`QFPA` with remainder predicates) every `QFPA` formula $\varphi$ admits a leaderless population protocol with $\mathrm{poly}(|\varphi|)$ states. Does there exist a polynomial $p$ such that **every** Presburger arithmetic formula $\varphi$—possibly containing arbitrary alternating quantifiers—is computed on all populations of size at least $2$ by a population protocol with at most $p(|\varphi|)$ states (where $|\varphi|$ counts operators, binary coefficient bit-lengths, and input variables)?

**Open Problem (`LIPIcs.STACS.2020.40` / `arXiv:1910.04600v2`, Section 7 Conclusions):** *"The question of whether protocols with $\mathrm{poly}(|\varphi|)$ states exist for every PA formula $\varphi$, possibly with quantifiers, also remains open."*

## Known

- Angluin, Aspnes, Eisenstat, and Ruppert (`DC 2007`) proved that population protocols decide exactly the Presburger predicates, via a quantifier-elimination construction whose state count grows exponentially in both coefficient bit-length and formula connectives.
- Blondin, Esparza, Genest, Helfrich, and Jaax (`LIPIcs.STACS.2020.40` / `arXiv:1910.04600v2`) proved that every **quantifier-free** Presburger formula (`QFPA`, with threshold and remainder predicates) is computed in polynomial time by a leaderless population protocol with $O(\mathrm{poly}(|\varphi|))$ states, while proving (Section 7 Conclusions and `arXiv:1910.04600v2` Appendix D, `\label{thm:hardness:PA}`) that any algorithm constructing succinct protocols from arbitrary quantified `PA` formulas requires super-exponential time $2^{\omega(p(|\varphi|))}$ for every polynomial $p$.
- Subsequent advances—including fast succinct protocols for `QFPA` (Czerner, Guttenberg, Helfrich, and Esparza, `SAND 2022` / `JCSS 2024`, `arXiv:2202.11601v3`), double-exponential threshold lower/upper bounds (Czerner, `DISC 2024`, `arXiv:2204.02115v2`), and robust monadic protocols (`CONCUR 2026`, `arXiv:2604.27767v2`)—remain restricted to `QFPA` and do not resolve state complexity for quantified `PA` formulas.

In the primary source ([arXiv:1910.04600](https://arxiv.org/abs/1910.04600)), the authors state verbatim: "As part of this result, they presented a procedure that translates any formula $\varphi$ of quantifier-free PA with remainder predicates (which has the same expressive power as full PA) into a population protocol with $2^{O(\text{poly}(|\varphi|))}$ states that computes $\varphi$."

## Sources

- Michael Blondin, Javier Esparza, Blaise Genest, Martin Helfrich, and Stefan Jaax, "Succinct Population Protocols for Presburger Arithmetic", *37th International Symposium on Theoretical Aspects of Computer Science (STACS 2020)*, LIPIcs Vol. 154, pp. 40:1–40:15, [doi:10.4230/LIPIcs.STACS.2020.40](https://doi.org/10.4230/LIPIcs.STACS.2020.40), Section 7; [arXiv:1910.04600v2](https://arxiv.org/abs/1910.04600), Section 7 and Appendix D.
- Philipp Czerner, Roland Guttenberg, Martin Helfrich, and Javier Esparza, "Fast and Succinct Population Protocols for Presburger Arithmetic", *SAND 2022* / *JCSS 2024*, [arXiv:2202.11601v3](https://arxiv.org/abs/2202.11601).
