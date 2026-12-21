# Is strong bisimulation finiteness for $\varepsilon$-free pushdown systems decidable in $\mathsf{EXPTIME}$?

## Question

A pushdown system $P=(Q,\Gamma,A,\Delta)$ with an initial configuration $q_0X_0$ is (strong) bisimulation finite, or bisimilarity regular, if the infinite labelled transition system it generates is strongly bisimilar to some finite labelled transition system (the finite system is existentially quantified and unbounded a priori). For $\varepsilon$-free pushdown systems (no silent transitions), is deciding strong bisimulation finiteness in $\mathsf{EXPTIME}$, matching the $\mathsf{EXPTIME}$-hard lower bound?

## Known

Decidability was first shown by Jančar (2014) with an Ackermannian bound. Göller and Pawel Parys, "Bisimulation Finiteness of Pushdown Systems Is Elementary" (LICS 2020, arXiv:2005.06285), gave an elementary upper bound (membership in $\mathsf{6EXPSPACE}$ for the $\varepsilon$-free case). Göller and Parys, "Weak Bisimulation Finiteness of Pushdown Systems With Deterministic $\varepsilon$-Transitions Is 2-EXPTIME-Complete" (SODA 2023; full version arXiv:2608.10583, August 2026), settled the deterministic-$\varepsilon$ case as $\mathsf{2EXPTIME}$-complete, but their $\mathsf{2EXPTIME}$-hardness reduction relies on deterministic $\varepsilon$-popping transitions; for the $\varepsilon$-free case the best lower bound stays $\mathsf{EXPTIME}$-hardness (Kučera–Mayr 2002; Srba 2002). Closing this gap — in particular deciding whether the $\varepsilon$-free case lies in $\mathsf{EXPTIME}$ — is open as of 2026. The problem was originally posed on 2022 presentation slides (slide 38 of a Parys talk), which returned HTTP 403 and could not be verified directly; the open status is confirmed through the two arXiv papers above, which are cited in place of the slides. This is distinct from strong bisimilarITY on BPA against a given process (CS-D-VER-0013) and from strong regularity decidability for PA (CS-D-VER-0065), which concern a decidability rather than an exact-complexity question for a different model.

## Sources

- [Bisimulation Finiteness of Pushdown Systems Is Elementary](https://arxiv.org/abs/2005.06285)
- [Weak Bisimulation Finiteness of Pushdown Systems With Deterministic epsilon-Transitions Is 2-ExpTime-Complete](https://arxiv.org/abs/2608.10583)
