# Is the almost-sure multi-energy-parity problem for simple stochastic games and MDPs decidable?

## Question

A turn-based simple stochastic game has states owned by Maximizer, Minimizer, or a random player, $d$-dimensional integer energy weights on edges, and natural-number priorities on states. Given an initial state $v_0$ and initial credit vector $k\in\mathbb{N}^d$, the almost-sure multi-energy-parity problem asks whether Maximizer has a strategy that, against every Minimizer strategy, guarantees with probability $1$ that all $d$ energy coordinates stay non-negative forever while the least priority seen infinitely often is even. Is this problem decidable (for both simple stochastic games and MDPs)?

## Known

Mayr, Schewe, Totzke and Wojtczak (Simple Stochastic Games with Almost-Sure Energy-Parity Objectives are in NP and coNP, FoSSaCS 2021, arXiv:2101.06989) prove that for a single energy dimension ($d=1$) the almost-sure energy-parity problem for simple stochastic games is decidable and lies in $\mathsf{NP}\cap\mathsf{coNP}$ (Maximizer may need infinite memory in MDPs). Their conclusion states: “Some partial results on Markov chains and MDPs have been obtained in [13,2,3], but the decidability of the almost-sure problem for stochastic multi-energy-parity games (and MDPs) remains open.” Non-stochastic multi-energy parity games are decidable (Chatterjee–Doyen 2012; Jurdziński–Lazić–Schmitz 2015). For $d\ge2$ with randomness only partial results (Markov chains, restricted MDPs) are known; general decidability is open as of December 2026. Related game entries CS-D-VER-0001/0008/0061 and CS-F-ALG-0010 concern different objectives (parity, SSG-in-P, one-counter/mean-payoff energy). The Lean statement is a decidability claim about real game objects.

## Sources

- [Simple Stochastic Games with Almost-Sure Energy-Parity Objectives are in NP and coNP](https://arxiv.org/abs/2101.06989)
