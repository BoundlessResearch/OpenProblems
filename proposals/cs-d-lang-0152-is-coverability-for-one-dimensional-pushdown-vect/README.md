# Is coverability for one-dimensional pushdown vector addition systems (1-PVASS / 1GVAS) in PSPACE?

## Question

A one-dimensional pushdown vector addition system (1-PVASS) is, up to logspace equivalence, a one-dimensional grammar-controlled VAS (1GVAS): a context-free grammar whose terminals are binary-encoded integer counter updates. A derived terminal word $w=a_1\cdots a_\ell$ is admissible if all of its prefix sums $\sum_{i\le j} a_i$ (for $0\le j\le\ell$) are nonnegative, and the start nonterminal covers if it derives some admissible terminal word. Is the coverability (admissible-derivation) problem for 1-PVASS / 1GVAS decidable in deterministic polynomial space?

## Known

Leroux, Sutre and Totzke (On the Coverability Problem for Pushdown Vector Addition Systems in One Dimension, ICALP 2015, arXiv:1503.04018) prove coverability decidable and in EXPSPACE in dimension one; their conclusion states "The exact complexity is open, and so is the decidability of the problem for larger dimensions." Englert, Hofman, Lasota, Lazic, Leroux and Totzke (A lower bound for the coverability problem in acyclic pushdown VAS, IPL 167 (2021) 106079) prove the problem PSPACE-hard, so a PSPACE upper bound would make it PSPACE-complete; the gap PSPACE-hard to EXPSPACE remains open, with no 2025-2026 resolution. A different question about the same object is on the site, CS-D-LANG-0124 (reachability for one-dimensional grammar VASS in elementary time).

## Sources

- [On the Coverability Problem for Pushdown Vector Addition Systems in One Dimension](https://arxiv.org/abs/1503.04018)
