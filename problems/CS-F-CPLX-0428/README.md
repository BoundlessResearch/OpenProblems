# Tight NP-Hardness of Concave Maximum Coverage ($\varphi$-MaxCoverage) for Linearly Growing Concave Functions ($\varphi(n) \neq o(n)$)

## Question

Does the tight $\mathrm{NP}$-hardness-of-approximation bound of Barman, Fawzi, and Fermé (STACS 2021, Theorem 4) for $\varphi$-$\mathrm{MaxCoverage}$ remain true when $\varphi(n) \neq o(n)$?

Specifically, for the canonical normalized, nondecreasing, concave family $\varphi_c(0) = 0$, $\varphi_c(1 + t) = 1 + (1 - c)t$ with $c \in (0, 1)$, where the relax-and-round algorithm achieves approximation ratio $\alpha_{\varphi_c} = 1 - c/e$, is it $\mathrm{NP}$-hard to approximate $\varphi_c$-$\mathrm{MaxCoverage}$ within a factor of $1 - c/e + \varepsilon$ for every $\varepsilon > 0$?

## Known

- Given subsets $T_1, \dots, T_m \subseteq [n]$, weights $w_a \in \mathbb{Q}_{>0}$, and budget $k$, $\varphi$-$\mathrm{MaxCoverage}$ maximizes $C^\varphi(S) = \sum_{a \in [n]} w_a \varphi(|S|_a)$ over $|S| = k$.
- Barman, Fawzi, and Fermé (STACS 2021) gave a polynomial-time algorithm achieving approximation ratio $\alpha_\varphi := \min_{x \in \mathbb{N}^*} \frac{\mathbb{E}[\varphi(\mathrm{Poi}(x))]}{\varphi(\mathbb{E}[\mathrm{Poi}(x)])}$ (Poisson concavity ratio) and proved matching $\mathrm{NP}$-hardness (factor $\alpha_\varphi + \varepsilon$) whenever $\varphi(n) = o(n)$ (even with unit weights $w_a = 1$).
- For $\varphi_c(0) = 0$, $\varphi_c(1 + t) = 1 + (1 - c)t$ ($c \in (0, 1)$), $\varphi_c(n) \neq o(n)$; the problem is easy for $c = 0$ ($\varphi_0(n) = n$), hard to $1 - 1/e + \varepsilon$ for $c = 1$ (classic $\mathrm{MaxCoverage}$), and the algorithm achieves $\alpha_{\varphi_c} = 1 - c/e$ (matching curvature bounds), while tightness remains open (Conclusion, p. 9:15; reaffirmed in Fahrbach–Liaee–Zadimoghaddam, `arXiv:2605.06900`, May 2026).

In the primary source ([arXiv:2010.00970](https://arxiv.org/abs/2010.00970)), the authors state verbatim: "As special cases, we improve the result of [Barman et al., IPCO, 2020] about maximum multi-coverage, that was based on the unique games conjecture, and we recover the result of [Dudycz et al., IJCAI, 2020] on multi-winner approval-based voting for geometrically dominant rules."

## Sources

- Siddharth Barman, Omar Fawzi, and Paul Fermé, "Tight Approximation Guarantees for Concave Coverage Problems", *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, LIPIcs Vol. 187, Article 9, pp. 9:1–9:17 (`10.4230/LIPIcs.STACS.2021.9`), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.9/LIPIcs.STACS.2021.9.pdf) and [`arXiv:2010.00970v3`](https://arxiv.org/abs/2010.00970).
