# Does $(1-\varepsilon)$-approximating Max-Cut in a graph stream require $\Omega(n^C)$ passes or $\Omega(n)$ space for every $C$?

## Question

A simple undirected graph on $n$ vertices is presented as a stream of its edges. A streaming algorithm makes one or more sequential passes over the stream using $s$ bits of working memory and outputs an estimate of the Max-Cut value. It $(1-\varepsilon)$-approximates Max-Cut if, with probability at least $2/3$, the estimate lies in $[(1-\varepsilon)\,\mathrm{OPT},\,\mathrm{OPT}]$ where $\mathrm{OPT}$ is the maximum cut size. Is the following true: for every $C>0$ there exists $\varepsilon>0$ such that every streaming algorithm that $(1-\varepsilon)$-approximates Max-Cut uses $\Omega(n^C)$ passes or $\Omega(n)$ space?

## Known

The problem is Conjecture 5 in Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for CSPs" (arXiv:2510.10714, 2025), Section 5, a SIGACT-News-style column collecting open lower-bound conjectures. It is the $(1-\varepsilon)$, polynomial-pass end of the active multi-pass Max-Cut line. Assadi, Kol, Saxena and Yu (FOCS 2020) showed that single-pass $(1-\varepsilon)$-approximation needs $\Omega(n)$ space and that $\Omega(\log(1/\varepsilon))$ passes are needed below $n^{o(1)}$ space; Fei, Minzer and Wang (Multi-Pass Streaming Lower Bounds for Approximating Max-Cut, arXiv:2503.23404, 2025) proved a $k$-pass space bound of $\Omega_\varepsilon(n^{1/3}/k)$ for $(1/2+\varepsilon)$-approximation; Liu, Nguyen, Singer and Woodruff (arXiv:2605.09814, ICALP 2026) study the one-pass $(1-\varepsilon)$ space complexity. None of these establishes the conjectured polynomial-pass-versus-linear-space tradeoff for near-optimal approximation. Searches of arXiv and the web in December 2026 found no resolution; recent pass-labelled streaming papers (e.g. arXiv:2606.13583 on bipartiteness testing, arXiv:2610.19460 on learning-augmented streaming) do not refute it. Related site entries: CS-E-STRM-0013 (Singer Conjecture 1), and the broader frontier entries CS-E-STRM-0041/0069/0071 on $(1/2+\varepsilon)$ and $\log(1/\varepsilon)$ passes.

## Sources

- [Nine lower bound conjectures on streaming approximation algorithms for CSPs](https://arxiv.org/abs/2510.10714)
- [Multi-Pass Streaming Lower Bounds for Approximating Max-Cut](https://arxiv.org/abs/2503.23404)
