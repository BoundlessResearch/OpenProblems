# Is there an exponential cycle-weighted upper bound on Eulerian orientations of regular pseudographs matching the Srimani–Verstraete–Yang lower bound?

## Question

Let $\varepsilon(G)$ be the number of Eulerian orientations of an $n$-vertex $d$-regular pseudograph $G$, let $S_d(n)=2^{-dn/2}\binom{d}{d/2}^n$ be the Lieb–Wu–Schrijver baseline, let $\lambda=(d-1)\log(1+1/(d-1))$, and let $\ell(G)=\sum_{i\ge1}\ell_i(G)/(d-1)^i$ be the weighted cycle functional, where $\ell_i(G)$ counts simple cycles of length $i$. For every even $d\ge4$, does there exist a constant $c_d>0$ such that $\varepsilon(G)\le\exp(c_d\lambda\ell(G))\cdot S_d(n)$ for every $n$-vertex $d$-regular pseudograph $G$?

## Known

Srimani, Verstraete and Yang (Counting Eulerian Orientations in Regular Graphs, arXiv:2611.29726, submitted November 2026) prove the lower bound $\varepsilon(G)\ge\exp(\lambda\ell(G))\,S_d(n)$, which they say "sharply improves the lower bound of Lieb, Wu and Schrijver" and is "almost tight for random regular graphs", and (Conjecture C) conjecture the companion upper bound: "we conjecture for each even $d\ge4$ that there exists a constant $c_d>0$ such that $\varepsilon(G)\le\exp(c_d\lambda\ell(G))\cdot S_d(n)$ for every $n$-vertex $d$-regular pseudograph." The problem is tied to Schrijver's conjecture (their multigraph bound implies the known $d=4$ case) and to residual-entropy estimates. An arXiv search (December 2026) by title and abstract ("Eulerian orientations") found no 2025–2026 resolution; arXiv:2609.06701 is a different 4-regular bound.

## Sources

- [Counting Eulerian Orientations in Regular Graphs](https://arxiv.org/abs/2611.29726)
