# Is coverability for one-dimensional pushdown vector addition systems (1-PVASS / 1GVAS) in PSPACE?

## Question

A one-dimensional pushdown vector addition system (1-PVASS) is, up to logspace equivalence, a one-dimensional grammar-controlled VAS (1GVAS): a context-free grammar (with $\varepsilon$-productions permitted) whose terminals are binary-encoded integer counter updates (logspace-equivalent to unary $\{-1, 1\}$ updates by Proposition 1 of Englert et al., 2021). Starting at counter value $0$ with target $\ge 0$ (logspace-equivalent to arbitrary $(c, d)$-coverability via $S' \to c\,S\,(-d)$), a derived terminal word $w = a_1 \cdots a_\ell$ is admissible if all of its prefix sums $\sum_{i \le j} a_i$ ($0 \le j \le \ell$) are non-negative, and the start nonterminal covers if it derives some admissible terminal word. Is the coverability (admissible-derivation) problem for 1-PVASS / 1GVAS decidable in deterministic polynomial space ($\mathsf{PSPACE}$)?

## Known

Jérôme Leroux, Grégoire Sutre, and Patrick Totzke ("On the Coverability Problem for Pushdown Vector Addition Systems in One Dimension", ICALP 2015, arXiv:1503.04018v3, Section 7 "Conclusion", p. 12) prove coverability decidable and in $\mathsf{EXPSPACE}$ in dimension one; the final sentence of Section 7 states verbatim: *"The exact complexity is open, and so is the decidability of the problem for larger dimensions."* Matthias Englert, Piotr Hofman, Sławomir Lasota, Ranko Lazić, Jérôme Leroux, and Juliusz Straszyński ("A lower bound for the coverability problem in acyclic pushdown VAS", *Information Processing Letters* 167 (2021) 106079, doi:10.1016/j.ipl.2020.106079) prove the problem $\mathsf{PSPACE}$-hard, so a $\mathsf{PSPACE}$ upper bound would make it $\mathsf{PSPACE}$-complete.

Recent 2025–2026 breakthroughs settled *reachability* decidability for 1-PVASS (Bizière and Czerwiński, STOC 2025, arXiv:2411.02386) and arbitrary-dimension PVASS (Guttenberg, Keskin, and Meyer, LICS 2026, arXiv:2504.05015, `LIPIcs.LICS.2026.53`), with thin 1-GVAS reachability narrowed to $\mathcal{F}_{2k}$ (arXiv:2602.05315, February 2026). However, these reachability results do not close the $\mathsf{PSPACE}$-hard to $\mathsf{EXPSPACE}$ complexity gap for 1-PVASS coverability, which remains open as of December 2026. Distinct from site entry `CS-D-LANG-0124` (elementary-time reachability for 1-GVAS).

## Sources

- [On the Coverability Problem for Pushdown Vector Addition Systems in One Dimension (arXiv:1503.04018)](https://arxiv.org/abs/1503.04018)
- [Englert, Hofman, Lasota, Lazić, Leroux & Straszyński, IPL 167 (2021) 106079](https://doi.org/10.1016/j.ipl.2020.106079)
- [Bizière & Czerwiński, STOC 2025 (arXiv:2411.02386)](https://arxiv.org/abs/2411.02386)
- [Guttenberg, Keskin & Meyer, LICS 2026 (arXiv:2504.05015)](https://arxiv.org/abs/2504.05015)
