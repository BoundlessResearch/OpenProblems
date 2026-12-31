# Hardness Self-Amplification for Planted k-Orthogonal Vectors

## Question

For $k \ge 2$ and $\alpha(n) = \omega(1)$, Kühnemann, Polak, and Rosen (`LIPIcs.ESA.2025.95` / `arXiv:2505.00206v2`) define the model distribution $k\text{-}\mathrm{OV}_\alpha^0(n)$ over $k$ collections $U_1, \dots, U_k \in \{0,1\}^{n \times d}$ of dimension $d = \alpha(n) \log n$ with i.i.d. $p$-biased entries $p = 1 - 2^{-2k/\alpha(n)}$ (yielding no-instances with probability at least $1 - n^{-k}$), and the planted distribution $k\text{-}\mathrm{OV}_\alpha^1(n)$ obtained by sampling $(s_1, \dots, s_k) \in [n]^k$ uniformly and running $\mathrm{Plant}(U, s_1, \dots, s_k)$ so that every subset of $k - 1$ planted vectors remains i.i.d. $p$-biased while the $k$-tuple is orthogonal with probability $1$.

Can a black-box reduction amplify the success probability of algorithms for the search or decision variants of planted $k$-$\mathrm{OV}$ (from a weak advantage above trivial guessing, e.g., failing only with probability $1 - o(1)$ or $1/2 - o(1)$, to high probability $1 - o(1)$ or $1 - 1/\mathrm{poly}(n)$) at only a small ($n^{o(1)}$ / subpolynomial) overhead in running time, thereby matching the $n^{k - o(1)}$ fine-grained average-case hardness regime?

**Open Problem (`LIPIcs.ESA.2025.95` / `arXiv:2505.00206v2`, Section 1.4 "Open problems"):** *"Hardness self-amplification for planted $k$-OV remains an open problem."*

## Known

From the source abstract (arXiv:2505.00206):

> "In the $k$-Orthogonal Vectors ($k$-OV) problem we are given $k$ sets, each containing $n$ binary vectors of dimension $d=n^{o(1)}$, and our goal is to pick one vector from each set so that at each coordinate at least one vector has a zero."


- Kühnemann, Polak, and Rosen give two average-case search-to-decision reductions for planted $k$-OV exploiting $(k - 1)$-wise independence: a binary-search reduction with $O(\log n)$ failure-probability overhead, and a random-resampling counter reduction (`Section 7`) losing only a constant factor in failure probability.
- Because both reductions amplify the failure probability by at least a constant (or logarithmic) factor, basing average-case search hardness on a *weak* decision conjecture (such as Conjecture 10, ruling out distinguishing $k\text{-}\mathrm{OV}_\alpha^0(n)$ from $k\text{-}\mathrm{OV}_\alpha^1(n)$ in $n^{k-\varepsilon}$ time with constant advantage) requires decision-to-decision hardness self-amplification.
- Analogous hardness self-amplification is known for planted clique (Hirahara and Shimizu, `STOC 2023`) and for the search variant of planted $k$-SUM and related additive problems (Agrawal et al., `STOC 2023`), whereas no black-box self-amplification is known for either search or decision planted $k$-OV.

## Sources

- David Kühnemann, Adam Polak, and Alon Rosen, "The Planted Orthogonal Vectors Problem", *33rd Annual European Symposium on Algorithms (ESA 2025)*, LIPIcs Vol. 351, pp. 95:1–95:17, [doi:10.4230/LIPIcs.ESA.2025.95](https://doi.org/10.4230/LIPIcs.ESA.2025.95); full version [arXiv:2505.00206v2](https://arxiv.org/abs/2505.00206), Sep 2025, Sections 1.4 and 2–4.
