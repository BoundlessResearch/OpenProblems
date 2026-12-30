# Does $(1/2+\varepsilon)$-approximating Max-Cut in a single adversarial-order pass require $\Omega(n\log n)$ space?

## Question

A simple undirected graph on $n$ vertices is presented as a stream of its edges in an adversarial order. A single-pass streaming algorithm reads the stream once using $s$ bits of working memory and outputs an estimate of the Max-Cut value; it $(1/2+\varepsilon)$-approximates Max-Cut if, with probability at least $2/3$, the estimate lies in $[(1/2+\varepsilon)\,\mathrm{OPT},\,\mathrm{OPT}]$ where $\mathrm{OPT}$ is the maximum cut size. Is the following true: for every $\varepsilon>0$, every single-pass algorithm that $(1/2+\varepsilon)$-approximates Max-Cut on every adversarial ordering of every $n$-vertex graph uses $s=\Omega(n\log n)$ space?

## Known

This is Conjecture 2 in Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for CSPs" (arXiv:2510.10714, 2025), stated verbatim: "For every eps > 0, every single-pass adversarial-ordering streaming algorithm which (1/2 + eps)-approximates Max-Cut uses Omega(n log n) space." It is the adversarial-order companion of Conjecture 1 (random order). An $\Omega(n)$ space lower bound for single-pass $(1/2+\varepsilon)$-approximation is known (Theorem 4.1 of the survey, from Kapralov–Krachun, STOC 2019); the conjecture asks to add the logarithmic factor for adversarial orders. Searches of arXiv and the web in December 2026 found no resolution. Related site entries are the other Singer conjectures already catalogued: CS-E-STRM-0013 (Conjecture 1, random-order $\Omega(n)$); this entry fills the previously missing Conjecture 2.

## Sources

- [Nine lower bound conjectures on streaming approximation algorithms for CSPs](https://arxiv.org/abs/2510.10714)
