# Given k and a VASS, is it decidable whether its coverability language is accepted by some k-dimensional history-deterministic VASS?

## Question

A $d$-dimensional $\varepsilon$-free VASS has finitely many states, an initial state, accepting states and letter-labelled transitions with effects in $\mathbb{Z}^d$; runs start with all counters $0$ and must keep them nonnegative, and under coverability semantics a word is accepted iff some run reading it ends in an accepting state. A VASS is history-deterministic if a resolver, seeing only the transitions taken so far and the next letter, can choose transitions so that every accepted word is read along an accepting run. The language $k$-HDness problem takes as input a number $k\ge1$ and a VASS $\mathcal A$ and asks whether some $k$-dimensional history-deterministic VASS has the same coverability language as $\mathcal A$. Is this problem decidable?

## Known

Bose, Purser and Totzke (History-deterministic Vector Addition Systems, CONCUR 2023, arXiv:2305.01981) prove (Theorem 17) that it is undecidable, for a given 3-VASS $\mathcal A$ under coverability semantics, whether $L(\mathcal A)$ is accepted by some history-deterministic VASS, by reduction from 2-counter-machine halting. The HD VASS built in the reduction has as many counters as the terminating run is long, and the authors write: "Therefore it remains open whether the language k-HDness problem is decidable, which ask whether there is an equivalent k-HDVASS for the given language." In the same paper, checking whether a given 2-VASS is itself history-deterministic is undecidable. Caveat: here $k$ is part of the input (the uniform problem); decidability for each fixed $k$ separately is a weaker reading. Later work (arXiv:2510.21514, undecidability of language equivalence for 2-dimensional HD/deterministic VASS, and work on k-ambiguity) does not settle the question; searches in December 2026 found no resolution. Alternative field: languages. Related entries on other history-determinism questions: CS-D-VER-0022 and CS-D-VER-0063.

## Sources

- [History-deterministic Vector Addition Systems](https://arxiv.org/abs/2305.01981)
