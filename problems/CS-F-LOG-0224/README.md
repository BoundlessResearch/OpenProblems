# Expressive Equivalence of Loop Propositional Dynamic Logic with the Intersection of Monadic Chain Logic and Weak MSO on Omega-Regular Tree Languages

## Question

Over the class of $\omega$-regular tree languages on infinite full binary trees, determine whether $\mathrm{MCL} \cap \mathrm{WMSO} = \mathrm{LPDL}$ (equivalently, whether every tree language definable simultaneously in Monadic Chain Logic and in Weak Monadic Second-Order logic is definable in Loop PDL / recognized by an alternating Hesitant Weak Tree automaton), or construct an $\omega$-regular tree language in $(\mathrm{MCL} \cap \mathrm{WMSO}) \setminus \mathrm{LPDL}$.

## Known

Over infinite, unordered, full binary trees, Benerecetti et al. study two extensions of Propositional Dynamic Logic ($\mathrm{PDL}$) with infinite-path operators: Harel-Sherman Loop PDL ($\mathrm{LPDL}$, adding $\mathrm{loop}(\rho)$ / $\langle \rho \rangle^{\infty} \varphi$ for infinite computations, distinct from description-logic self-reachability) and Streett's $\Delta\mathrm{PDL}$ (adding infinite repetition $\Delta(\rho)$). They establish the following exact expressiveness and automata characterizations over full binary trees:
- $\Delta\mathrm{PDL}$ is effectively equiexpressive with Monadic Chain Logic ($\mathrm{MCL}$, Theorem 5), a syntactic alternation-depth-2 fragment $L_{\mu}^{\Delta\mathrm{PDL}}$ of the modal $\mu$-calculus (Theorem 7), and Hesitant Parity Tree automata ($\mathrm{HPT}$).
- $\mathrm{LPDL}$ translates effectively into the alternation-free modal $\mu$-calculus ($\mathrm{AFL}_{\mu}$, Theorem 9) and hence into Weak Monadic Second-Order logic ($\mathrm{WMSO}$, Corollary 10), strictly containing Weak Monadic Chain Logic ($\mathrm{WMCL} = \mathrm{PDL}$). Moreover, $\mathrm{LPDL}$ is characterized exactly by a syntactic fragment $L_{\mu}^{\mathrm{LPDL}}$ of $\mathrm{AFL}_{\mu}$ (Theorem 13) and by alternating Hesitant Weak Tree automata ($\mathrm{HWT}$, Theorem 14), forming the strict hierarchy $\mathrm{HWT}_{\pm} < \mathrm{HWT} < \mathrm{HPT}$.
- Restricting to Words-on-Trees ($\mathrm{WoT}$) languages $\triangle[W]$ (trees whose infinite branches all belong to an $\omega$-regular word language $W$), they prove $\mathrm{LPDL} \cap \mathrm{WoT} = \mathrm{WMSO} \cap \mathrm{WoT}$ (Corollary 23), corresponding to Manna-Pnueli recurrence languages / deterministic Buchi word automata ($\mathrm{DBW}$, Lemma 22), which makes $\mathrm{LPDL}$-definability decidable for $\mathrm{WoT}$ languages. They similarly characterize $\mathrm{WMCL}$ and $\mathrm{FO}$ over $\mathrm{WoT}$ via safety and star-free safety languages (Lemma 26).

Because $\mathrm{LPDL} \subseteq \mathrm{MCL}$ and $\mathrm{LPDL} \subseteq \mathrm{WMSO}$, the inclusion $\mathrm{LPDL} \subseteq \mathrm{MCL} \cap \mathrm{WMSO}$ holds on all $\omega$-regular tree languages, and equality holds on $\mathrm{WoT}$ languages. Whether equality holds over all $\omega$-regular tree languages (Conjecture 8, Section 3; Open Question, Section 7) remains open.

Primary source open-problem quote: > "Over the class of $\omega$-regular tree languages, is it the case that $\mathrm{MCL} \cap \mathrm{WMSO} = \mathrm{LPDL}$?"

## Sources

- [PDL Strikes Back: Expressiveness and Definability on Words-on-Trees Languages (arXiv:2612.44710)](https://arxiv.org/abs/2612.44710)
