# Is there an integral 3/2-competitive algorithm for incremental vertex cover on forests?

## Question

In the incremental (offline, clairvoyant) model the full forest and the arrival order of its edges $e_1,\dots,e_m$ are known a priori; a solution is a nested sequence of integral vertex covers $C_1\subseteq C_2\subseteq\dots\subseteq C_m$ with each $C_t$ covering the first $t$ edges. Its competitive ratio is the worst-case ratio over prefix steps $t$ between $|C_t|$ and the minimum vertex cover of the first $t$ edges. Is there such a sequence that is $3/2$-competitive at every step on every incremental forest?

## Known

Péter Baligács, Bartłomiej Bosek, Yann Disser, Andreas Emil Feldmann, Jan Gutowski, Oksana Kępińska, Rian Neogi Putra and Anna Zych-Pawlewicz, "Incremental Vertex Cover" (ESA 2026, arXiv:2608.24630v1), write "It remains open what the competitive ratio of the integral version of the problem is" and state Conjecture 7, "There exists an integral 3/2-competitive algorithm for incremental vertex cover on forests." The fractional version admits a 3/2-competitive algorithm; for the integral version a ratio below 2 is known only for forests on at most 10 vertices. No resolution beyond that was found. The OpenAI release and the Valency list do not claim it.

## Sources

- [Incremental Vertex Cover](https://arxiv.org/abs/2608.24630)
