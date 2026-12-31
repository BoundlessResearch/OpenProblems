# Can Strong Epsilon-Nets for Three-Dimensional Euclidean Balls Grow as Omega((1/eps) log(1/eps))?

## Question

Let $\mathcal{B}_3$ be the family of all bounded open Euclidean balls in $\mathbb{R}^3$. For a nonempty finite point set $P \subset \mathbb{R}^3$ and $\varepsilon \in (0, 1]$, a subset $N \subseteq P$ is a *strong $\varepsilon$-net* for $(P, \mathcal{B}_3)$ if $N \cap B \neq \emptyset$ for every ball $B \in \mathcal{B}_3$ satisfying $|B \cap P| \ge \varepsilon |P|$. Let $\tau_{\mathcal{B}_3}(P, \varepsilon)$ denote the minimum cardinality of a strong $\varepsilon$-net for $(P, \mathcal{B}_3)$, and define the worst-case extremal function
$$F_{\mathcal{B}_3}(\varepsilon) := \sup_{\substack{P \subset \mathbb{R}^3 \\ 0 < |P| < \infty}} \tau_{\mathcal{B}_3}(P, \varepsilon).$$

Does $F_{\mathcal{B}_3}(\varepsilon)$ grow on the order of $\Omega((1/\varepsilon)\log(1/\varepsilon))$ as $\varepsilon \to 0^+$, i.e., do there exist constants $c > 0$ and $\varepsilon_0 \in (0, 1]$ such that $F_{\mathcal{B}_3}(\varepsilon) \ge c\, \varepsilon^{-1} \ln(1/\varepsilon)$ for all $\varepsilon \in (0, \varepsilon_0]$?

> "Whether the net size can grow on the order of (1/epsilon) log(1/epsilon) in the worst case remains open."
> "Can one attain the lower bound $\Omega(\varepsilon^{-1}\log(1/\varepsilon))$ for $F_{\mathcal{B}_3}$ asked for in [31, Open Problem 5]?"
> — Xu Cao, Wenxuan Xiao, and Wenrui Zhao, *Superlinear Strong Epsilon-Nets for Three-Dimensional Euclidean Balls and Axis-Parallel Ellipses* (`arXiv:2612.15139v1`, Abstract & Open Problem 7.1).

The formalization in [TC1165.lean](../../Boundless/Problems/Curated/TC1165.lean) defines points in $\mathbb{R}^3$ [`Point3D`](../../Boundless/Problems/Curated/TC1165.lean#L35), squared Euclidean distance [`sqDist3D`](../../Boundless/Problems/Curated/TC1165.lean#L38), open balls [`inOpenBall3D`](../../Boundless/Problems/Curated/TC1165.lean#L42), strong $\varepsilon$-nets [`IsStrongEpsNet3DBalls`](../../Boundless/Problems/Curated/TC1165.lean#L47), and the asymptotic lower-bound question [`StrongEpsNetBalls3DLogGrowth`](../../Boundless/Problems/Curated/TC1165.lean#L56), accompanied by the singleton sanity witness [`sanity_singleton_one_net`](../../Boundless/Problems/Curated/TC1165.lean#L65).

## Known

From the source abstract (arXiv:2612.15139):

> "How many points of a finite set in three dimensions are needed to hit every ball containing at least an epsilon fraction of the set?"


- Since $\mathcal{B}_3$ has VC-dimension $4$, the Haussler–Welzl / Komlós–Pach–Woeginger theorem yields the upper bound $F_{\mathcal{B}_3}(\varepsilon) \le (4 + o(1)) \varepsilon^{-1} \ln(1/\varepsilon)$.
- For 2D disks, linear-size strong $\varepsilon$-nets of size $O(1/\varepsilon)$ exist (Matoušek–Seidel–Welzl / Pyrga–Ray). For 3D Euclidean balls, the Handbook of Discrete and Computational Geometry (Mustafa & Varadarajan, 3rd ed., Ch. 47, 2017, Open Problem 5) recorded only a linear $\Omega(1/\varepsilon)$ lower bound and asked whether $\Omega(\varepsilon^{-1}\log(1/\varepsilon))$ is attainable.
- Cao, Xiao, and Zhao (`arXiv:2612.15139v1`, Dec 2026, Theorem 1.1) proved the first superlinear lower bound $\liminf_{\varepsilon \downarrow 0} \frac{\varepsilon F_{\mathcal{B}_3}(\varepsilon)}{\ln\ln(1/\varepsilon)} \ge 1$ (matching the $\Omega(\varepsilon^{-1}\log\log(1/\varepsilon))$ rate for planar axis-parallel rectangles and ellipses), leaving the full gap between $\Omega(\varepsilon^{-1}\log\log(1/\varepsilon))$ and $O(\varepsilon^{-1}\log(1/\varepsilon))$ open.

## Sources

- Xu Cao, Wenxuan Xiao, and Wenrui Zhao, *Superlinear Strong Epsilon-Nets for Three-Dimensional Euclidean Balls and Axis-Parallel Ellipses*, `arXiv:2612.15139v1` [cs.CG], 09 Dec 2026, https://arxiv.org/abs/2612.15139.
- Nabil H. Mustafa and Kasturi R. Varadarajan, *Epsilon-Approximations and Epsilon-Nets*, Handbook of Discrete and Computational Geometry, 3rd ed., Ch. 47, 2017 (`arXiv:1702.03676`), https://arxiv.org/abs/1702.03676.
