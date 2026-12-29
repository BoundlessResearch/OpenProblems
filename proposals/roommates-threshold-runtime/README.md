# How fast can one find an (n-1)-stable roommate matching on 2n agents?

## Question

For $n\ge 4$, each of $2n$ agents strictly ranks all other agents. Write $r_i(j)$ for the rank of $j$ on agent $i$'s list, starting at one for the best choice. Find a perfect pairing $M$ with no agents not paired with each other $i,j$ satisfying both $r_i(M(i))-r_i(j)\ge n-1$ and $r_j(M(j))-r_j(i)\ge n-1$.

What is the optimal worst-case time for this search problem? For concreteness take explicit rank tables on a word RAM with logarithmic word size. Can one approach quadratic time?

## Known

Hegarty proves existence at this threshold. The constructive proof gives a naive $O(n^5)$ bound by testing up to $O(n^3)$ candidates, each in quadratic time.

The threshold is fixed at the universal guarantee. The challenge is to exploit the structure of the candidate pairings to avoid repeated full tests, without optimizing the stability parameter separately for each input.

## Sources

- [On t-stable matchings for roommates Part I: Existence and algorithmic complexity](https://arxiv.org/abs/2612.27472), arXiv:2612.27472 (2026), Theorem 1.4 and the runtime question at the end of Section 4.
