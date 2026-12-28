# Hardness of Extensive Collision Finding in Randomized Oscillating Single-Layer Neural Networks

## Question

Fix an odd integer $K \ge 1$, a threshold half-width $\kappa > 0$, a separation parameter $\delta \in (0, 1)$, and a compression density $\alpha \in (0, 1)$ with $m = \lfloor \alpha n \rfloor$. For each input dimension $n \ge 1$, sample:
- an $m \times n$ weight matrix $A \in \mathbb{R}^{m \times n}$ with independent entries $A_{ij} \sim \mathcal{N}(0, 1/n)$, and
- row-wise independent random thresholds $t_{ij} \sim \mathrm{Unif}[-\kappa, \kappa]$ for $i \in [m]$ and $j \in [K]$,

defining the randomized oscillating coordinate-wise activation
$$\varphi_i(u) = \prod_{j=1}^{K} \mathrm{sign}(u - t_{ij}), \qquad \varphi(Ax)_i = \varphi_i\bigl((Ax)_i\bigr),$$
with the convention $\mathrm{sign}(0) = 1$ (so $\mathrm{sign}(z) = 1$ for $z \ge 0$ and $-1$ for $z < 0$). A pair $(x, y) \in \{-1, +1\}^n \times \{-1, +1\}^n$ is a **$\delta$-extensive collision** if
$$\varphi(Ax) = \varphi(Ay) \qquad \text{and} \qquad |x^\top y| \le (1 - \delta)n.$$

For fixed odd $K \ge 1$, $\kappa > 0$, and $\delta \in (0, 1)$, does there exist a threshold $\alpha_\star \in (0, 1)$ such that for every density $\alpha \in [\alpha_\star, 1)$, no probabilistic polynomial-time algorithm given $(A, t)$ can find a $\delta$-extensive collision with non-negligible probability?

## Known

In *Collision Resistance of Single-Layer Neural Nets* (`arXiv:2606.03807v1`, June 2026; concurrently IACR ePrint `2026/1143`), **Marco Benedetti, Andrej Bogdanov, Enrico M. Malatesta, Marc Mézard, Gianmarco Perrupato, Alon Rosen, Nikolaj I. Schwartzbach, and Riccardo Zecchina** initiated the algorithmic study of collision finding in single-layer binary neural networks $x \mapsto \varphi(Ax)$ for $A \sim \mathcal{N}(0, 1/n)^{m \times n}$ and $x \in \{-1, +1\}^n$.

Key results established in `arXiv:2606.03807`:
1. **Low-density positive-tail algorithm (Theorem 1.1):** Whenever $\varphi$ is constant on $[\kappa, \infty)$ (covering both the asymmetric binary perceptron $\kappa = 0$ and the symmetric binary perceptron in the small-$\kappa$ regime), for sufficiently small $\delta < \delta_0$, $\alpha < \alpha_0(\delta)$, and $\kappa \le c/\sqrt{\alpha}$, an efficient online algorithm finds $\delta$-extensive collisions with constant probability via an exponential potential over pointwise-minimum margins.
2. **Overlap gap property and online lower bound (Theorems 1.2 & 1.3):** For the randomized odd-$K$ oscillating activation $\varphi_i(u) = \prod_{j=1}^K \mathrm{sign}(u - t_{ij})$, when $\kappa^2 \ge C/\alpha$ and $K \ge C \kappa / \sqrt{\delta}$, the space of $\delta$-extensive collisions satisfies an ensemble $r$-wise overlap gap property ($r$-OGP), ruling out every online collision finder with success probability better than $2^{-\Omega(\alpha n)}$. (This complements statistical-physics replica and AMP predictions for the periodic square-wave perceptron in Benedetti et al., *J. Stat. Mech.* 2025, `arXiv:2506.05197`.)
3. **Open conjecture (Conjecture 1.4 & Definition 3.1):** Extending hardness from the restricted online model to general probabilistic polynomial-time algorithms (including spectral, algebraic, lattice-based, low-degree, message-passing, or quantum methods) remains open:
   > *"For fixed constants $K \in \mathbb{N}$, $\kappa > 0$, and $\delta > 0$, there exists a threshold $\alpha_\star < 1$ such that for all $\alpha \ge \alpha_\star$, no polynomial-time algorithm can find a $\delta$-extensive collision with non-negligible probability. We leave confirming this conjecture, or finding algorithmic counterexamples, as an open direction for future work."*

## Lean statement

Re-formalized faithfully in [`TC1122.lean`](../../Boundless/Problems/Curated/TC1122.lean) as [`DriveCurated.Batch216.TC1122.OscillatingSingleLayerCollisionHardness`](../../Boundless/Problems/Curated/TC1122.lean) against Lean `v4.36.0` / Mathlib `v4.36.0` (replacing the batch submission's inverted deterministic integer-weight positive claim and `Classical.choose` disconnected `finder`). Constructs the exact joint probability space `instanceMeasure m n K κ` using `MeasureTheory.Measure.pi` over i.i.d. `ProbabilityTheory.gaussianReal 0 ⟨1 / n, _⟩` matrix entries, i.i.d. `ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-κ) κ)` thresholds, and `MeasureTheory.Measure.infinitePi` fair coins (`ProbabilityTheory.bernoulliMeasure`); defines the odd-$K$ oscillating activation `oscAct` (`signReal z = if 0 ≤ z then 1 else -1`) and `IsDeltaExtensiveCollision`; and models randomized PPT adversaries (`CollisionAdversary`) via a finite-state two-tape bit-oracle Turing machine (`runAdvTM`) reading arbitrary-precision binary bits of `(A, t)` via prefix-free queries (`realOracle` / `encodeNatPF`) within `polyBound c p n` steps. Includes eight proved sanity and infrastructure theorems: `decodeNatPF_encodeNatPF`, `odd_K_pos`, `oscAct_tail_pos`, `oscAct_tail_neg`, `isDeltaExtensiveCollision_ne`, `isProbabilityMeasure_instanceMeasure`, `collisionSuccessProb_le_one`, and `zeroFuelAdv_successProb_eq_zero`.

## Sources

- [Collision Resistance of Single-Layer Neural Nets (Benedetti, Bogdanov, Malatesta, Mézard, Perrupato, Rosen, Schwartzbach, and Zecchina, arXiv 2026)](https://arxiv.org/abs/2606.03807)
- [Collision Resistance of Single-Layer Neural Nets (Benedetti, Bogdanov, Malatesta, Mézard, Perrupato, Rosen, Schwartzbach, and Zecchina, IACR ePrint 2026/1143)](https://eprint.iacr.org/2026/1143)
- [Overlap Gap and Computational Thresholds in the Square Wave Perceptron (Benedetti, Bogdanov, Malatesta, Mézard, Perrupato, Rosen, Schwartzbach, and Zecchina, J. Stat. Mech. 2025)](https://arxiv.org/abs/2506.05197)
