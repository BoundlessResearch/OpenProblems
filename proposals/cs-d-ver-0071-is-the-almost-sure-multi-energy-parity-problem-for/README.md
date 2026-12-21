# Is the almost-sure multi-energy-parity problem for simple stochastic games and MDPs decidable?

## Question

Consider a finite-state turn-based zero-sum perfect-information simple stochastic game (SSG) whose states are partitioned among Maximizer, Minimizer, and a random player (with rational positive transition probabilities on random states), equipped with $d$-dimensional integer energy weights ($d \ge 2$) on edges and natural-number priorities on states. Energy constraints are lower-bound-only (no upper cap). Given an initial state $v_0$ and initial credit vector $k \in \mathbb{N}^d$, the almost-sure multi-energy-parity problem asks whether Maximizer has an arbitrary (possibly infinite-memory; pure or randomized) strategy that, against every Minimizer strategy, guarantees with probability $1$ that all $d$ energy coordinates remain non-negative forever while the least priority seen infinitely often is even. Is this problem decidable for simple stochastic games, and is it decidable for the one-player special cases of maximizing MDPs and minimizing MDPs (whose decidability statuses are distinct)?

## Known

Mayr, Schewe, Totzke, and Wojtczak ("Simple Stochastic Games with Almost-Sure Energy-Parity Objectives are in NP and coNP", FoSSaCS 2021, arXiv:2101.06989) prove that for a single energy dimension ($d=1$) the almost-sure energy-parity problem for simple stochastic games is decidable and lies in $\mathsf{NP}\cap\mathsf{coNP}$ (Maximizer may require infinite memory even in MDPs). Their conclusion states: “Some partial results on Markov chains and MDPs have been obtained in [13,2,3], but the decidability of the almost-sure problem for stochastic multi-energy-parity games (and MDPs) remains open.”

In the non-stochastic setting, multi-energy parity games are decidable via Abdulla, Mayr, Sangnier, and Sproston (CONCUR 2013, arXiv:1306.2806, *Solving Parity Games on Integer Vectors*) and Colcombet, Jurdziński, Lazić, and Schmitz (LICS 2017, arXiv:1704.05626, *Perfect Half Space Games*); finite-memory synthesis for multi-energy objectives was studied by Chatterjee, Randour, and Raskin (CONCUR 2012, arXiv:1201.5073). For $d \ge 2$ with randomness, subsequent 2023–2026 work—including Dantam and Mayr (MFCS 2023, arXiv:2307.05762, doi:10.4230/LIPIcs.MFCS.2023.38; ICALP 2024, arXiv:2404.14522, doi:10.4230/LIPIcs.ICALP.2024.133; CONCUR 2026, arXiv:2606.19324, doi:10.4230/LIPIcs.CONCUR.2026.30) and Lemke and Bisping (CONCUR 2025, arXiv:2505.14691)—addresses related stochastic/energy game fragments, while general decidability of almost-sure multi-energy-parity for SSGs and MDPs remains open as of December 2026. Related game entries CS-D-VER-0001/0008/0061 and CS-F-ALG-0010 concern different objectives (parity, SSG-in-P, one-counter energy, mean-payoff games).

## Sources

- [Simple Stochastic Games with Almost-Sure Energy-Parity Objectives are in NP and coNP (FoSSaCS 2021)](https://arxiv.org/abs/2101.06989)
- [Solving Parity Games on Integer Vectors (CONCUR 2013)](https://arxiv.org/abs/1306.2806)
- [Perfect Half Space Games (LICS 2017)](https://arxiv.org/abs/1704.05626)
- [Dantam & Mayr, MFCS 2023](https://arxiv.org/abs/2307.05762)
- [Dantam & Mayr, ICALP 2024](https://arxiv.org/abs/2404.14522)
- [Lemke & Bisping, CONCUR 2025](https://arxiv.org/abs/2505.14691)
- [Dantam & Mayr, CONCUR 2026](https://arxiv.org/abs/2606.19324)
