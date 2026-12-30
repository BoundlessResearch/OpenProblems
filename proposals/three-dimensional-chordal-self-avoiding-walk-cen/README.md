# Three-Dimensional Chordal Self-Avoiding Walk Center-Visit Conjecture

## Question

Let $\mathbb{B} \subset \mathbb{R}^3$ be the three-dimensional unit ball, let $a \in \partial\mathbb{B}$ be its north pole ($\theta = 0$), and let $b \in \partial\mathbb{B}$ be a boundary point at polar angle $\theta \in [0, \pi]$. Does the scaling limit (equivalently, the critical $R \to \infty$ then $r \to 0^+$ asymptotic behavior on the cubic lattice ball $D_R$) of the probability $\mathbb{P}_{a,b;\mathbb{B}}[\gamma \cap B_r(0) \neq \emptyset]$ that a chordal three-dimensional self-avoiding walk $\gamma$ from $a$ to $b$ in $\mathbb{B}$ visits a small centred ball $B_r(0)$ satisfy $\mathbb{P}_{a,b;\mathbb{B}}[\gamma \cap B_r(0) \neq \emptyset] \simeq C\, r^{\Delta_\bullet} |\sin(\theta/2)|^3$ as $r \to 0$, where $\Delta_\bullet = 3 - 1/\nu$ is the bulk pinching-field scaling dimension?

## Known

- In *Three-dimensional self-avoiding walks, restriction and conformal field theory* (`arXiv:2612.14802v1`, December 2026), Denis Bernard translates the discrete domain-restriction property of self-avoiding walks into a field-theoretic operator product expansion (OPE) framework in arbitrary dimension $d$, showing that conditioning on infinitesimal boundary neighborhoods is governed by the normal–normal component $T_{nn}$ of the stress tensor of dimension $d$.
- The boundary OPE yields small-angle asymptotics $\theta^d$ as $\theta \to 0$, and Bernard conjectures (Conjecture 1, `eq:conj-centre`, together with its conformally covariant off-center and boundary extensions Conjectures 2–3) that no higher-angle corrections appear, giving the exact single-power angular factor $|\sin(\theta/2)|^d$.
- The formula is proved exact in $d = 2$ via $\mathrm{SLE}_{8/3}$ ($\sin^2(\theta/2)$, $\Delta_\bullet = 2/3$) and holds for Brownian excursions in every $d \ge 1$ (matching the expected $d \ge 4$ SAW scaling limit with $\Delta_\bullet = d - 2$). In $d = 3$, Bernard's cubic-lattice Monte Carlo simulations up to radius $R = 96.5$ measure an angular exponent $3.00 \pm 0.01$, while both a theoretical derivation of the single-power property without a Virasoro algebra and a rigorous continuum scaling-limit proof in $d = 3$ remain open.

In the primary source ([arXiv:2612.14802](https://arxiv.org/abs/2612.14802)), the authors state verbatim: "In three dimensions this leads us to conjecture that the probability that a chordal SAW in the unit ball, from the north pole to a boundary point at polar angle $\theta$, visits a small ball at the centre behaves as $|\sin(\theta/2)|^3$."

## Sources

- Denis Bernard (2026), *Three-dimensional self-avoiding walks, restriction and conformal field theory* ([arXiv:2612.14802v1](https://arxiv.org/abs/2612.14802)), Abstract, Section 3.3 (Conjecture 1), and Section 5.
