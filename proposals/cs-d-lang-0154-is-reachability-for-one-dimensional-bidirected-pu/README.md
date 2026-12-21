# Is reachability for one-dimensional bidirected pushdown VASS (1-bPVASS) in polynomial time?

## Question

A one-dimensional pushdown VASS (1-PVASS) has one non-negative integer counter and an unbounded pushdown stack; it is bidirected when every transition $(q,\delta,\mathrm{op},q')$ has its exact reverse $(q',-\delta,\mathrm{op}^{-1},q)$ present. Given a well-formed bidirected 1-PVASS and control states $s,t$, the reachability question asks whether the configuration $(s,0,\varepsilon)$ reaches $(t,0,\varepsilon)$. Ganardi et al. show the problem is P-hard and in PSPACE. Is it decidable in deterministic polynomial time?

## Known

Moses Ganardi, Rupak Majumdar, Andreas Pavlogiannis, Lia Schütze and Georg Zetzsche, "Reachability in Bidirected Pushdown VASS" (ICALP 2022, LIPIcs.ICALP.2022.124; arXiv:2204.11799), prove reachability for bidirected PVASS decidable, and in the one-dimensional case show it lies in PSPACE (and in P when stack height is polynomially bounded). They write "in the one-dimensional case, the problem is in PSPACE, whereas P-hardness was shown in [21]. Thus, the exact complexity, both in the general and the one-dimensional case, remains open." No 2023-2026 resolution was found (the February 2026 thin-grammar 1-GVAS work, arXiv:2602.05315, does not settle it). This is distinct from the coverability and other VASS questions on the site. The OpenAI release and the Valency list do not claim it.

## Sources

- [Reachability in Bidirected Pushdown VASS](https://arxiv.org/abs/2204.11799)
