# Competitive Online Min-Cost Perfect Matching with Convex Delays on General Metric Spaces

## Question

In the **Min-Cost Perfect Matching with Convex Delays (`MPMD-Convex`)** problem, requests arrive online in continuous time on a finite $n$-point metric space $(V, d)$, and every request matched at time $t$ after arriving at time $a(r)$ incurs a non-decreasing, convex delay cost $f(t - a(r))$ in addition to the metric connection distance between matched pairs. Does there exist a competitive online algorithm (deterministic or randomized against an oblivious adversary) for `MPMD-Convex` on **general finite metric spaces** (beyond uniform metrics)?

**Open Problem (`LIPIcs.APPROX-RANDOM.2026.25` / `arXiv:2607.00536v1`, Section 5 Discussions and Open Problems):** *"As the majority of smooth convex delay functions have been covered on uniform metrics, the natural open problem is to design an algorithm for convex delays on more general metrics."*

## Known

- On $n$-point **uniform** metrics, Liu, Pan, Wang, and Wattenhofer (`ISAAC 2018`) established deterministic $\Theta(n)$ bounds and randomized $\Omega(\log n)$ lower bounds for smooth convex delay functions satisfying $f(0) = f'(0) = 0$.
- Gan, Sun, and Umboh (`LIPIcs.APPROX-RANDOM.2026.25` / `arXiv:2607.00536v1`, July 2026) showed that when $f$ is a monotone convex polynomial (or suitable smooth convex function) with $f'(0) > 0$, a deterministic $T$-impatient algorithm achieves $O(1)$ competitiveness on uniform metrics for fixed metric distance $2\delta$ (with competitive ratio depending on $\delta$), while noting in Section 1.3 and Section 5 that no competitive algorithm is known for convex delays beyond uniform metrics.
- Recent late-2026 advances on general metrics—including `arXiv:2610.21285` (October 2026, deterministic $O(\log n)$ for linear and concave delays) and `arXiv:2611.05769` (November 2026, noncrossing delays where earlier requests have derivatives *at most* those of later requests, strictly generalizing concave rather than convex delays)—leave convex delays on general metrics open.

In the primary source ([arXiv:2607.00536](https://arxiv.org/abs/2607.00536)), the authors state verbatim: "We study the online min-cost perfect matching with delay (MPMD) problem where $m$ requests arrive in a metric space of $n$ points."

## Sources

- Junhao Gan, Xiao Sun, and Seeun William Umboh, "Online Matching with Size-Based and Convex Delays", *APPROX/RANDOM 2026*, LIPIcs Vol. 392, pp. 25:1–25:17, [doi:10.4230/LIPIcs.APPROX-RANDOM.2026.25](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2026.25), Section 1.3 and Section 5; [arXiv:2607.00536v1](https://arxiv.org/abs/2607.00536).
- Xingwu Liu, Zhida Pan, Yuyi Wang, and Roger Wattenhofer, "Impatient Online Matching", *ISAAC 2018*, LIPIcs Vol. 126, pp. 56:1–56:14, [doi:10.4230/LIPIcs.ISAAC.2018.56](https://doi.org/10.4230/LIPIcs.ISAAC.2018.56).
