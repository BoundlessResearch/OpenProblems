# Are counter-free hesitant weak tree automata exactly as expressive as $\mathrm{CTL}^*\cap\mathrm{AFL}_\mu$ (equivalently $\mathrm{MPL}\cap\mathrm{WMSO}$)?

## Question

Counter-free hesitant weak tree automata ($\mathrm{HWT}_{\mathrm{cf}}$) are alternating tree automata that are weak (states partition into components, each uniformly accepting or rejecting, with transitions only to lower components), hesitant (each non-transient component is purely existential or purely universal), visible, and counter-free (whenever a component has a run on $w^n$ from a state back to itself it also has a run on $w$). Benerecetti et al. prove that $\mathrm{HWT}_{\mathrm{cf}}$ capture $\mathrm{PCTL}$ (CTL with past). Conjecture 1 asserts that $\mathrm{HWT}_{\mathrm{cf}}$ are as expressive as $\mathrm{CTL}^*\cap\mathrm{AFL}_\mu$ and, equivalently, as $\mathrm{MPL}\cap\mathrm{WMSO}$ (monadic path logic intersected with weak monadic second-order logic): is this expressive equivalence true?

## Known

Benerecetti, Della Monica, Matteo, Mogavero and Puppis ("Deciding the Common Fragment of CTL with Past and LTL", MFCS 2026, arXiv:2606.30405v1, 29 Jun 2026) introduce $\mathrm{HWT}_{\mathrm{cf}}$ and prove the inclusion chain $\mathrm{HWT}_{\mathrm{cf}}\subseteq \mathrm{HT}_{\mathrm{cf}}\cap\mathrm{AWT}\subseteq \mathrm{MPL}\cap\mathrm{WMSO}$. Conjecture 1 states verbatim: "$\mathrm{HWT}_{\mathrm{cf}}$ are as expressive as $\mathrm{CTL}^*\cap\mathrm{AFL}_\mu$, and, equivalently, as $\mathrm{MPL}\cap\mathrm{WMSO}$." The Conclusions say "The obvious final open question regards the truth of Conjecture 1", so it is the authors' main remaining open problem. A positive answer would give a Rabin-style automata characterization bridging branching-time temporal logic and monadic path logic. This is distinct from the parametric-timed-automata and pushdown-automaton decidability entries in the verification field (e.g. CS-D-VER-0007, CS-D-VER-0041). No 2025–2026 resolution is recorded (arXiv/web searches for "counter-free hesitant weak tree automata", "HWT_cf CTL* AFL_mu", Benerecetti/Mogavero/Puppis 2025–2026).

## Sources

- [Deciding the Common Fragment of CTL with Past and LTL](https://arxiv.org/abs/2606.30405)
