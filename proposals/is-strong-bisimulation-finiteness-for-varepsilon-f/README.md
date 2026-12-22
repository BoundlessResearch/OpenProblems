# Is strong bisimulation finiteness for $\varepsilon$-free pushdown systems decidable in $\mathsf{EXPTIME}$?

## Question

An $\varepsilon$-free pushdown system (PDS) is a finite tuple $P = (Q, \Gamma, A, \Delta)$ consisting of finite sets of control states $Q$, stack alphabet $\Gamma$, action alphabet $A$, and rewrite rules $\Delta \subseteq Q \times \Gamma \times A \times Q \times \Gamma^*$ (without loss of generality $|\beta| \le 2$ for each rule $(p, X, a, q, \beta) \in \Delta$, defining transition semantics $p X \gamma \xrightarrow{a} q \beta \gamma$ on the potentially infinite labelled transition system $L(P)$). Given $P$ and an initial configuration $q_0 X_0$, the system is *(strong) bisimulation finite* (bisimilarity regular) if the pointed LTS $(L(P), q_0 X_0)$ is strongly bisimilar to some finite pointed LTS $(L', s_0)$ (existentially quantified, with no a priori size bound). Is strong bisimulation finiteness for $\varepsilon$-free pushdown systems decidable in $\mathsf{EXPTIME}$, matching the $\mathsf{EXPTIME}$-hardness lower bound?

## Known

Decidability was first proved by Petr Jančar (MFCS 2016, doi:10.4230/LIPIcs.MFCS.2016.52; arXiv:1305.0516; *J. Comput. Syst. Sci.* 109:22–44, 2020) via two semi-decision procedures calling Sénizergues's bisimulation equivalence algorithm as a black box; plugging in the Ackermannian upper bound for bisimulation equivalence (Jančar & Schmitz, 2019, arXiv:1901.07170) yielded an Ackermannian upper bound. Stefan Göller and Paweł Parys ("Bisimulation Finiteness of Pushdown Systems Is Elementary", LICS 2020, arXiv:2005.06285) gave the first elementary upper bound ($\mathsf{6\text{-}EXPSPACE}$ for the $\varepsilon$-free case).

Subsequently, Stefan Göller and Paweł Parys ("Weak Bisimulation Finiteness of Pushdown Systems With Deterministic $\varepsilon$-Transitions Is 2-ExpTime-Complete", SODA 2023, pp. 2777–2815, doi:10.1137/1.9781611977554.ch105; full version retroactively deposited as arXiv:2608.10583, August 2026) proved $\mathsf{2\text{-}EXPTIME}$-completeness with deterministic $\varepsilon$-transitions—which **also lowers the upper bound for the $\varepsilon$-free special case to $\mathsf{2\text{-}EXPTIME}$**. On slide 38 of their FIT 2022 slides (`slides-2022-pda-regularity.pdf`), Göller and Parys state verbatim: *"Open problem: complexity for systems without e-transitions — upper bound: 2-EXPTIME; lower bound: EXPTIME [Kučera/Mayr 02, Srba 02]"* (immediately followed by: *"Generalize the proof to other classes of infinite systems"*). Closing the $\mathsf{EXPTIME}$-hard to $\mathsf{2\text{-}EXPTIME}$ gap for $\varepsilon$-free PDSs remains open as of December 2026.

Distinct from site entries `CS-D-VER-0013` (exact complexity—$\mathsf{EXPTIME}$ vs. $\mathsf{2\text{-}EXPTIME}$—of strong bisimilarity between two BPA processes), `CS-D-VER-0065` (strong regularity decidability for PA), `CS-D-VER-0077` (weak regularity decidability for pushdown processes with unrestricted $\varepsilon$-transitions), and `CS-D-VER-0021` (strong bisimilarity complexity between two configurations of real-time pushdown processes).

## Sources

- [Bisimulation Finiteness of Pushdown Systems Is Elementary (LICS 2020, arXiv:2005.06285)](https://arxiv.org/abs/2005.06285)
- [Weak Bisimulation Finiteness of Pushdown Systems With Deterministic $\varepsilon$-Transitions Is 2-ExpTime-Complete (SODA 2023, arXiv:2608.10583)](https://arxiv.org/abs/2608.10583)
- [SODA 2023 Proceedings (doi:10.1137/1.9781611977554.ch105)](https://doi.org/10.1137/1.9781611977554.ch105)
- [Göller & Parys, FIT 2022 Slides (slide 38)](https://www.mimuw.edu.pl/~parys/publications/slides-2022-pda-regularity.pdf)
