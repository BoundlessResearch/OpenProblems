# Does Seymour's dyadic conjecture hold for ideal binary clutters — does the dual packing LP always have a dyadic optimum?

## Question

A clutter $\mathcal C$ on a finite ground set is an antichain of nonempty subsets. It is binary if the symmetric difference of any three of its members contains a member, and ideal if for every nonnegative integer weight vector $w$ the covering LP $\min\{w\cdot x : x\ge0,\ \sum_{e\in S}x_e\ge1\ \text{for all }S\in\mathcal C\}$ attains its optimum at an integral $0/1$ point. The dual (packing) LP is $\max\{\sum_S y_S : y\ge0,\ \sum_{S\ni e}y_S\le w_e\ \text{for all }e\}$. A rational is dyadic if it equals $a/2^k$ for integers $a,k\ge0$. Question: for every ideal binary clutter $\mathcal C$ and every nonnegative integer weight vector $w$, does the dual packing LP admit an optimal solution $y$ all of whose coordinates are dyadic?

## Known

This is Seymour's dyadic conjecture (1975) restricted to binary clutters. Alghasi, Guenin and Tunçel, "The Local Dyadic Conjecture" (arXiv:2610.29197, 21 October 2026; IPCO 2026), Section 1.3, state verbatim: "The restriction of Conjecture 1 to binary clutters remains open and is therefore of particular interest." The conjecture is known to hold for several structured families, and the cited paper proves a local version establishing an optimal dual packing supported on at most six active dual variables; the general binary-ideal case is open. Searches of arXiv and the web in December 2026 found no resolution. Related site entry CS-F-OPT-0032 (the Conforti–Cornuéjols packing-property versus max-flow–min-cut conjecture) concerns a different property of clutters and is not a duplicate.

## Sources

- [The Local Dyadic Conjecture](https://arxiv.org/abs/2610.29197)
