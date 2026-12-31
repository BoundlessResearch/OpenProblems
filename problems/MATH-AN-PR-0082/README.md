# Does the Traveling-Wave Existence Threshold v >= v_** Generalize to General Light-Tailed Jump Distributions?

## Question

Consider the deterministic mean-field limit (MFL) of a large-scale system of particles on $\mathbb{R}$ executing independent positive jumps at Poisson rate $\lambda > 0$ with jump-size probability measure $\mu$ on $(0, \infty)$ (CDF $J(u) = \mu((-\infty, u])$) together with unit-rate pairwise forward synchronization jumps. A *traveling wave shape (TWS)* of speed $v > 0$ is a continuously differentiable probability CDF $\phi : \mathbb{R} \to [0, 1]$ satisfying
$$v \phi'(x) = \lambda \int_{-\infty}^{x} \phi'(y)\bigl(1 - J(x - y)\bigr)\,dy + \phi(x)\bigl(1 - \phi(x)\bigr) \qquad (x \in \mathbb{R}).$$

Assume $\mu$ has a finite exponential moment on some $(0, \alpha)$ ($\alpha > 0$), and define the critical speed
$$v_{**} := \inf\left\{ \frac{\lambda \int_0^\infty e^{\zeta u}\,d\mu(u) - \lambda + 1}{\zeta} : \zeta > 0,\ \int_0^\infty e^{\zeta u}\,d\mu(u) < \infty \right\}.$$

For every $\lambda > 0$ and every positive jump-size distribution $\mu$ with $\alpha > 0$, does a unique (up to horizontal shift) traveling wave shape exist for every speed $v \ge v_{**}$, and fail to exist for every speed $v < v_{**}$?

> "We conjecture that these results for exponential jump sizes generalize to general jump sizes."
> "Conjecture 15. Suppose the jump size distribution $J(\cdot)$ is such that $\alpha > 0$. Then: (i) The unique TWS exists for any speed $v \ge v_{**}$, and does not exist for speeds $v < v_{**}$."
> — Yuliy Baryshnikov and Alexander L. Stolyar, *A large-scale particle system with independent jumps and distributed synchronization* (`arXiv:2311.17052v3` / *Adv. Appl. Probab.* 57(2), 2025, Abstract and Section 11.1, Conjecture 15(i)).

The formalization in [SE975.lean](../../Boundless/Problems/Curated/SE975.lean) defines the jump CDF [`jumpCDF`](../../Boundless/Problems/Curated/SE975.lean#L38), exponential moment condition [`HasExpMoment`](../../Boundless/Problems/Curated/SE975.lean#L42), speed curve [`speedCurve`](../../Boundless/Problems/Curated/SE975.lean#L50), critical speed [`criticalSpeed`](../../Boundless/Problems/Curated/SE975.lean#L54), traveling wave shapes [`IsTravelingWaveShape`](../../Boundless/Problems/Curated/SE975.lean#L60), Conjecture 15(i) [`TravelingWaveGeneralJumpThreshold`](../../Boundless/Problems/Curated/SE975.lean#L78), and the CDF bounds sanity lemma [`sanity_tws_bounds`](../../Boundless/Problems/Curated/SE975.lean#L95).

## Known

From the source abstract (arXiv:2311.17052):

> "We study a system consisting of $n$ particles, moving forward in jumps on the real line."


- Baryshnikov and Stolyar (`arXiv:2311.17052v3`, *Adv. Appl. Probab.* 57(2), 2025, pp. 677–707) proved the minimum speed selection principle $\lim_{n \to \infty} v_n = v_{**}$ and convergence to deterministic MFLs for general jump-size distributions with $\alpha > 0$.
- In the special case of exponentially distributed jump sizes, the non-local integro-differential equation (10) reduces to a 2D planar ODE; using parabolic barriers in phase space, Theorem 10 proves that a unique TWS exists iff $v \ge v_{**}$ (and Theorem 14 derives sharp MFL speed bounds from initial right-tail exponents).
- For general light-tailed jump-size distributions ($\alpha > 0$), equation (10) remains genuinely non-local and Conjecture 15 (parts (i)–(iv)) remains open.

## Sources

- Yuliy Baryshnikov and Alexander L. Stolyar, *A large-scale particle system with independent jumps and distributed synchronization*, `arXiv:2311.17052v3` [math.PR], Aug 2024 (*Advances in Applied Probability* 57(2), Jun 2025, pp. 677–707), https://arxiv.org/abs/2311.17052.
