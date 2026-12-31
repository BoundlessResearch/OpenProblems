# Does the Černý conjecture hold for synchronizing one-cluster automata (reset word of length at most $(n-1)^2$)?

## Question

A complete deterministic automaton (semi-automaton) on $n\ge 1$ states over a finite alphabet is synchronizing if some word (a reset word) sends every state to a single state. It is one-cluster if some letter $a$ acts so that the functional digraph of $a$ has a single cycle (equivalently, there is a state $s$ reached from every state by a positive power of $a$). Does every synchronizing one-cluster automaton on $n$ states admit a reset word of length at most $(n-1)^2$?

## Known

This is the restriction of the Černý conjecture (CS-D-LANG-0002, "How short can a reset word be?") to the one-cluster subclass. Volkov's survey "List of Results on the Černý Conjecture and Reset Thresholds for Synchronizing Automata" (arXiv:2508.15655) lists one-cluster automata among the classes for which the conjecture "remains open, but a quadratic (in the number of states) upper bound on the minimum length of reset words is known". Steinberg proved the tight $(n-1)^2$ Černý bound for one-cluster automata whose unique cycle has prime length; for general cycle length only a quadratic (not $(n-1)^2$) upper bound is established. A Jul 2026 preprint, Zhu, "The Černý Conjecture for One-Cluster Automata via Annular Spectral Descent" (arXiv:2607.19675), claims a full proof of the $(n-1)^2$ bound for all synchronizing one-cluster automata, but it is an unrefereed, single-author, OpenAI-Codex (GPT-5.6)-assisted preprint and has not been independently verified; the status is therefore kept open pending peer review. Searches of arXiv and the web in December 2026 found no refereed resolution. Distinct from the one-cluster neighbours on the site: CS-D-LANG-0075 (Szykuła–Vorel conjecture for Eulerian automata), CS-H-NLP-0006 (Černý conjecture for completely reachable automata), CS-D-VER-0003 (Cardoso's subset-synchronization conjecture).

## Sources

- [List of Results on the Černý Conjecture and Reset Thresholds for Synchronizing Automata](https://arxiv.org/abs/2508.15655)
