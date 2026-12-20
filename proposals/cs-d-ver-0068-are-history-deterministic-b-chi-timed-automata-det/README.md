# Are history-deterministic Büchi timed automata determinizable?

## Question

A timed automaton over a finite alphabet has finitely many states and real-valued clocks, and transitions with clock guards and resets; it is history-deterministic if some strategy, choosing each transition from the timed prefix read so far, builds an accepting run on every accepted infinite timed word. Is every history-deterministic Büchi timed automaton equivalent (same timed $\omega$-language) to a deterministic Büchi timed automaton?

## Known

Bose, Henzinger, Lehtinen, Schewe and Totzke (History-deterministic Timed Automata, LMCS 20(4), 2024, arXiv:2304.03183) show that history-deterministic safety and reachability timed automata are determinizable, while history-deterministic coBüchi timed automata are not (Theorem 4.15). Their conclusion states: "We leave open the comparative expressiveness of history-deterministic Büchi timed automata: are they determinizable?"; they conjecture a positive answer via region-based resolvers with finite memory. The related entry CS-D-VER-0063 (from the same paper) asks whether history-determinism is decidable for timed Büchi and coBüchi automata, a different question; CS-D-VER-0023 concerns untimed succinctness. arXiv searches (titles with "history-deterministic" and timed; abstracts with "good-for-games" and "timed automata") and a web search in December 2026 found no resolution.

## Sources

- [History-deterministic Timed Automata](https://arxiv.org/abs/2304.03183)
