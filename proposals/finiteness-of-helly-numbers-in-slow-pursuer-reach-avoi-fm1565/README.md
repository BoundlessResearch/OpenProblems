# Finiteness of Helly Numbers in Slow-Pursuer Reach-Avoid Games

## Question

1. For slow-pursuer reach-avoid games $\mathfrak{G}_{d}^{(\nu)}$ in $\mathbb{R}^{d}$ ($d \ge 2$) with arbitrary capture radii and speed ratio $\nu \in (1/10, 1)$, determine whether the Helly number $h(\mathfrak{G}_{d}^{(\nu)})$ is finite or infinite (and whether a sharp critical threshold $\nu_{c}(d) \in [1/10, 1]$ separates finite and infinite Helly numbers).
2. For slow-pursuer reach-avoid games with equal capture radii and any fixed $\nu \in (0, 1)$, determine whether the Helly number is finite as a function of $(d, \nu)$ or diverges to $+\infty$. (A companion geometric obstruction in Remark 10 also leaves open an upper bound on $h(\mathfrak{G}_{2}^{[h_{o}]})$ with $h_{o}$ closed convex obstacles, where Theorem 6 gives $h(\mathfrak{G}_{2}^{[h_{o}]}) \ge h_{o} + 2$.)

## Known

Consider a multi-player reach-avoid differential game in $\mathbb{R}^{d}$ ($d \ge 2$) consisting of $N$ pursuers $P_{1}, \dots, P_{N}$ with speeds $v_{i} > 0$, speed ratios $\nu_{i} = v_{i}/v_{E}$, and capture radii $r_{i} \ge 0$, playing against a single evader $E$ of speed $v_{E} > 0$ whose goal is to reach a closed target set $\Omega \subset \mathbb{R}^{d}$ without being captured. For an initial state configuration $\mathbf{X} = (\mathbf{x}_{P_{1}}, \dots, \mathbf{x}_{P_{N}}, \mathbf{x}_{E})$, the dominance region of pursuer $P_{i}$ is
$$A_{i}(\mathbf{X}) = \{\mathbf{z} \in \mathbb{R}^{d} : \|\mathbf{z} - \mathbf{x}_{P_{i}}\| - r_{i} - \nu_{i}\|\mathbf{z} - \mathbf{x}_{E}\| > 0\}.$$
By Lemma 1 of `arXiv:2612.25999v1`, $A_{i}(\mathbf{X})$ is bounded and strictly convex when $\nu_{i} > 1$, unbounded and convex when $\nu_{i} = 1$, and unbounded and nonconvex (the complement of a compact set) when $\nu_{i} < 1$. The coalition number $\kappa(\mathcal{G}, \mathbf{X}) = \min\{|C| : C \subseteq \mathcal{P}, \mathbf{X} \in \mathcal{W}_{C}\}$ measures the minimum number of pursuers sufficient to guarantee interception whenever the full team $\mathcal{P}$ can win, and the Helly number of a game class $\mathfrak{G}$ is defined as $h(\mathfrak{G}) = \kappa(\mathfrak{G}) + 1$ (Definition 3).

Under the three convexity hypotheses (H1) $\nu_{i} \ge 1$, (H2) convex target $\Omega$, and (H3) obstacle-free $\mathbb{R}^{d}$, Theorem 1 proves via an anchored Helly theorem on the dominance nerve (Lemma 3, Proposition 1) that $h(\mathfrak{G}_{d}) = d + 1$ exactly, and Theorem 5 shows that relaxing (H2) to a union of $K$ closed convex targets gives $h(\mathfrak{G}_{d}^{K}) = Kd + 1$ exactly. By contrast, when (H1) is dropped to slow pursuers with common speed ratio $\nu_{i} = \nu \in (0, 1)$, the dominance regions become nonconvex. Using a geometric fence construction with unequal capture radii, Theorem 4 proves that $h(\mathfrak{G}_{d}^{(\nu)}) = +\infty$ for every $\nu \in (0, 1/10]$; for equal capture radii in $\mathbb{R}^{2}$, Remark 7 proves the lower bound $h \ge \lceil c_{0}/\nu \rceil$ with $c_{0} = 2(3 - 2\sqrt{2})/(1 + \pi) \approx 0.0829$.

Primary source open-problem quote: > "Whether $h(\mathfrak{G}_{d}^{(\nu)})$ is finite for $\nu\in(\frac{1}{10},1)$, and whether the Helly number of the games with equal capture radii is finite for a fixed $\nu\in(0,1)$, are open."

## Sources

- [Helly Numbers of Reach-Avoid Games (arXiv:2612.25999)](https://arxiv.org/abs/2612.25999)
