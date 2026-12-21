# Is generalised soundness decidable for reset workflow nets with fewer than four resetting transitions?

## Question

A reset workflow net is a workflow net (unique source place $i$ with empty preset, unique sink place $f$ with empty postset, every node on a directed path from $i$ to $f$) extended with reset arcs $R\subseteq P\times T$; firing $t$ empties every place $p$ with $(p,t)\in R$ before producing output tokens. The net is $k$-sound if every marking reachable from $\{i:k\}$ can reach $\{f:k\}$, and generalised sound if it is $k$-sound for all $k\ge 1$. Is generalised soundness decidable when restricted to reset workflow nets in which fewer than four transitions reset at least one place?

## Known

For reset-free workflow nets generalised soundness is $\mathsf{PSPACE}$-complete (Blondin–Mazowiecki–Offtermatt, LICS 2022). For reset workflow nets, van Hee et al. (2010) showed 1-soundness, $k$-soundness, structural and classical soundness all undecidable. Michael Blondin, Alain Finkel, Piotr Hofman, Filip Mazowiecki and Philip Offtermatt, "Soundness of reset workflow nets" (LICS 2024; full version arXiv:2503.04440, March 2025), proved generalised soundness undecidable in general via a reduction from two-counter Minsky machines that uses four resetting transitions. In Section 5.1 they state verbatim: "The question about decidability of generalised soundness for reset workflow nets with fewer than four transitions that reset some places, remains open," and conjecture decidability for a single resetting transition. No 2025–2026 resolution has appeared. A specialist might also look for this under programming languages and automata (the `languages` field).

## Sources

- [Soundness of reset workflow nets](https://arxiv.org/abs/2503.04440)
