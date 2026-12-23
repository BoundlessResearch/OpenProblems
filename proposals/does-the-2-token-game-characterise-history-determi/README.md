# Does the 2-token game characterise history-determinism of limit-average automata?

## Question

Let $A$ be a total nondeterministic automaton on infinite words with rational transition weights, valued by $\mathrm{LimInfAvg}$ (the $\liminf$ of the averages of the first $n$ weights) or by $\mathrm{LimSupAvg}$. $A$ is history-deterministic if Eve has a resolver that picks each transition from the letters read so far and always builds a run whose value equals $A(w)$. In the 2-token game $G_2(A)$, in each round Adam plays a letter, Eve extends her run, and Adam then extends two token runs; Eve wins if the value of her run is at least the values of both token runs. Does Eve winning $G_2(A)$ imply that $A$ is history-deterministic? The question is asked for (i) $\mathrm{LimInfAvg}$ automata and (ii) $\mathrm{LimSupAvg}$ automata. (The converse implication always holds.)

## Known

Boker and Lehtinen (Token games and history-deterministic quantitative automata, LMCS 19(4):8, 2023) show that 1-token games characterise history-determinism of all quantitative automata on finite words and of $\mathrm{DSum}$, $\mathrm{Inf}$ and Reachability automata on infinite words, and that $G_2$ characterises it for $\mathrm{LimInf}$, $\mathrm{LimSup}$ and $\mathrm{Sup}$ automata. Section 6: \"Similarly, we leave open whether the G2 game also characterises history-determinism for limit-average automata and other quantitative automata.\" and \"The case of limit average automata is particularly interesting as it is a well-studied value-function.\" They note that the token games for limit-average are harder to solve, since their winning conditions cannot be encoded as parity conditions. The source says \"limit-average\" without fixing the variant, so both $\mathrm{LimInfAvg}$ and $\mathrm{LimSupAvg}$ are listed. For Boolean parity automata the 2-token conjecture was proved by Lehtinen and Prakash (arXiv:2503.24244, 2025), which does not treat limit-average automata. Searches of arXiv (history-deterministic in the title; history-deterministic with limit-average or mean-payoff; token games in the title) and a web search in December 2026 found no answer. Related site entries: CS-D-VER-0022 (complexity of history-determinism for parity automata, which builds on the 2-Token Theorem) and CS-D-VER-0044 (nested LimInfAvg emptiness).

## Sources

- [Token Games and History-Deterministic Quantitative Automata](https://lmcs.episciences.org/9922/pdf)
