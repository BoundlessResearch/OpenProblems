# Is reachability for one-dimensional bidirected pushdown VASS (1-bPVASS) in polynomial time?

## Question

A one-dimensional pushdown VASS (1-PVASS) is a tuple $(Q, \Gamma, T)$ consisting of a finite set of control states $Q$, a finite stack alphabet $\Gamma$, and a finite set of transitions $T \subseteq Q \times \mathbb{Z} \times \mathrm{Op}(\Gamma) \times Q$, where $\mathrm{Op}(\Gamma) = \{a, \bar{a} \mid a \in \Gamma\} \cup \{\varepsilon\}$ denotes push $a$, pop $a$, or stack no-op $\varepsilon$. A configuration is a triple $(q, x, w) \in Q \times \mathbb{N} \times \Gamma^*$: a transition $(q, \delta, \mathrm{op}, q') \in T$ moves $(q, x, w)$ to $(q', x + \delta, w')$ provided $x + \delta \ge 0$, where $w' = w a$ if $\mathrm{op} = a$, $w = w' a$ (so popping $\bar{a}$ requires $a$ on top of the stack) if $\mathrm{op} = \bar{a}$, and $w' = w$ if $\mathrm{op} = \varepsilon$. A 1-PVASS is *bidirected* (a 1-bPVASS) when every transition $(q, \delta, \mathrm{op}, q') \in T$ has its exact reverse $(q', -\delta, \mathrm{op}^{-1}, q) \in T$ (with $a^{-1} = \bar{a}$, $\bar{a}^{-1} = a$, $\varepsilon^{-1} = \varepsilon$). By Section 2 (p. 4) of Ganardi et al. (2022), unary and binary counter encodings are logspace interreducible for 1-bPVASS reachability. Given a 1-bPVASS and control states $s, t \in Q$, the reachability problem asks whether $(s, 0, \varepsilon)$ reaches $(t, 0, \varepsilon)$. Is 1-bPVASS reachability decidable in deterministic polynomial time?

## Known

Moses Ganardi, Rupak Majumdar, Andreas Pavlogiannis, Lia Schütze, and Georg Zetzsche ("Reachability in Bidirected Pushdown VASS", ICALP 2022, doi:10.4230/LIPIcs.ICALP.2022.124; arXiv:2204.11799v1, Section 1, p. 2) prove that reachability for general bidirected PVASS is decidable, and in the one-dimensional case show it lies in $\mathsf{PSPACE}$ (and in $\mathsf{P}$ when stack height is polynomially bounded). In Section 1 (p. 2), they write verbatim: *"in the one-dimensional case, the problem is in PSPACE, whereas P-hardness was shown in [21]. Thus, the exact complexity, both in the general and the one-dimensional case, remains open."* Here `[21]` in the ICALP 2022 proceedings (`[20]` in arXiv:2204.11799v1) refers to Ganardi, Majumdar, and Zetzsche (*The Complexity of Bidirected Reachability in Valence Systems*, LICS 2022, arXiv:2110.03654). Immediately following this remark, the authors turn to outlining their technical approach for bidirected PVASS reachability.

Recent 2024–2026 progress on adjacent PVASS models has not settled 1-bPVASS reachability: continuous 1-PVASS reachability was shown to be in $\mathsf{P}$ (CONCUR 2024, doi:10.4230/LIPIcs.CONCUR.2024.34); Bizière and Czerwiński (STOC 2025, arXiv:2411.02386) and Guttenberg, Keskin, and Meyer (LICS 2026, doi:10.4230/LIPIcs.LICS.2026.53, arXiv:2504.05015) advance directed/general VASS and pushdown-VASS reachability; and thin-grammar 1-GVAS reachability (arXiv:2602.05315) addresses a distinct model. Cross-referenced with site entries CS-D-LANG-0124 and CS-D-SWE-0050 (and PR #282 on related VASS/reachability questions), which concern distinct models. No resolution of 1-bPVASS polynomial-time reachability was found through December 2026.

## Sources

- [Reachability in Bidirected Pushdown VASS (arXiv:2204.11799)](https://arxiv.org/abs/2204.11799)
- [ICALP 2022 Proceedings (doi:10.4230/LIPIcs.ICALP.2022.124)](https://doi.org/10.4230/LIPIcs.ICALP.2022.124)
- [Ganardi, Majumdar & Zetzsche, LICS 2022 (arXiv:2110.03654)](https://arxiv.org/abs/2110.03654)
- [Continuous 1-PVASS Reachability (CONCUR 2024, doi:10.4230/LIPIcs.CONCUR.2024.34)](https://doi.org/10.4230/LIPIcs.CONCUR.2024.34)
- [Bizière & Czerwiński, STOC 2025 (arXiv:2411.02386)](https://arxiv.org/abs/2411.02386)
- [Guttenberg, Keskin & Meyer, LICS 2026 (arXiv:2504.05015)](https://arxiv.org/abs/2504.05015)
