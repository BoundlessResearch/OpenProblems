# Is the almost-sure multi-energy-parity problem for simple stochastic games and MDPs decidable?

## Question

Consider a finite-state turn-based zero-sum perfect-information simple stochastic game (SSG) whose states are partitioned among Maximizer, Minimizer, and a random player (with rational positive transition probabilities on random states), equipped with $d$-dimensional integer energy weights ($d \ge 2$) on edges and natural-number priorities on states. Energy constraints are lower-bound-only (no upper cap). Given an initial state $v_0$ and a given initial credit vector $k \in \mathbb{N}^d$ (or, in the unknown-credit variant, asking whether some finite initial credit exists), the almost-sure multi-energy-parity problem asks whether Maximizer has an arbitrary (possibly infinite-memory; pure or randomized) strategy that, against every (possibly infinite-memory; pure or randomized) Minimizer strategy, guarantees with probability $1$ that all $d$ energy coordinates remain non-negative forever while the least priority seen infinitely often is even. Is this problem decidable for simple stochastic games, and is it decidable for the one-player special cases of maximizing MDPs and minimizing MDPs (whose decidability questions are distinct)?

## Known

Mayr, Schewe, Totzke, and Wojtczak ("Simple Stochastic Games with Almost-Sure Energy-Parity Objectives are in NP and coNP", FoSSaCS 2021, doi:10.1007/978-3-030-71995-1_22; arXiv:2101.06989) prove that for a single energy dimension ($d=1$) the almost-sure energy-parity problem for simple stochastic games is decidable and lies in $\mathsf{NP}\cap\mathsf{coNP}$ (Maximizer may require infinite memory even in MDPs). In Section 7 ("Conclusion and Outlook", p. 19), their final sentence states verbatim: "Some partial results on Markov chains and MDPs have been obtained in [13,2,3], but the decidability of the almost-sure problem for stochastic multi-energy-parity games (and MDPs) remains open." (Immediately followed by Acknowledgments.)

In the non-stochastic setting, multi-energy parity games are decidable via Abdulla, Mayr, Sangnier, and Sproston (CONCUR 2013, arXiv:1306.2806, *Solving Parity Games on Integer Vectors*) and Colcombet, Jurdziński, Lazić, and Schmitz (LICS 2017, arXiv:1704.05626, *Perfect Half Space Games*); Chatterjee, Randour, and Raskin ("Strategy Synthesis for Multi-dimensional Quantitative Objectives", CONCUR 2012 / *Acta Informatica* 2014, arXiv:1201.5073) study finite-memory strategy synthesis for multi-dimensional energy and mean-payoff objectives with parity and existential initial credit in non-stochastic games.

Subsequent 2023–2026 work addresses adjacent fragments without settling general almost-sure multi-energy-parity for SSGs or MDPs:
- Dantam and Mayr (MFCS 2023, arXiv:2307.05762, doi:10.4230/LIPIcs.MFCS.2023.38): 1D energy-parity SSG value approximation in 2-NEXPTIME.
- Dantam and Mayr (ICALP 2024, arXiv:2404.14522v2, doi:10.4230/LIPIcs.ICALP.2024.133): finite-state MDPs with a 1D energy objective combined with a multi-dimensional strictly positive mean-payoff objective (showing exponential memory suffices and deciding the problem in pseudo-polynomial time).
- Lemke and Bisping (CONCUR 2025, arXiv:2505.14691, doi:10.4230/LIPIcs.CONCUR.2025.29): Galois energy games (non-stochastic quantitative reachability, without randomness or parity).
- Dantam and Mayr (CONCUR 2026, arXiv:2606.19324, doi:10.4230/LIPIcs.CONCUR.2026.30, *"Mean-Payoff-Parity and Lifting Strategies from MDPs to 2-Player Stochastic Games"*): strategy complexity of mean-payoff-parity and lifting strategies from MDPs to 2-player stochastic games (without energy constraints).

General decidability of almost-sure multi-energy-parity for SSGs and MDPs remains open as of December 2026. Related game entries CS-D-VER-0001/0008/0061 and CS-F-ALG-0010 concern different objectives (parity, SSG-in-P, one-counter energy, mean-payoff games).

## Sources

- [Simple Stochastic Games with Almost-Sure Energy-Parity Objectives are in NP and coNP (FoSSaCS 2021, arXiv:2101.06989)](https://arxiv.org/abs/2101.06989)
- [FoSSaCS 2021 Proceedings Version (doi:10.1007/978-3-030-71995-1_22)](https://doi.org/10.1007/978-3-030-71995-1_22)
- [Solving Parity Games on Integer Vectors (CONCUR 2013)](https://arxiv.org/abs/1306.2806)
- [Perfect Half Space Games (LICS 2017)](https://arxiv.org/abs/1704.05626)
- [Strategy Synthesis for Multi-dimensional Quantitative Objectives (CONCUR 2012 / Acta Informatica 2014, arXiv:1201.5073)](https://arxiv.org/abs/1201.5073)
- [Dantam & Mayr, MFCS 2023](https://arxiv.org/abs/2307.05762)
- [Dantam & Mayr, ICALP 2024](https://arxiv.org/abs/2404.14522)
- [Lemke & Bisping, CONCUR 2025](https://arxiv.org/abs/2505.14691)
- [Dantam & Mayr, Mean-Payoff-Parity and Lifting Strategies from MDPs to 2-Player Stochastic Games (CONCUR 2026)](https://arxiv.org/abs/2606.19324)
