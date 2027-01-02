# Differential Algebraicity and Error-Function Representability of Matern 5/2 Gaussian Process Implicit Surface Transmittance

## Question

For the centered unit-variance stationary Matern $5/2$ Gaussian process with correlation $r(u) = (1 + |u| + u^{2}/3)e^{-|u|}$, is the ray transmittance function $T(L) = \mathbb{P}[X(t) > 0 \text{ on } [0, L] \mid X(0) > 0]$ differentially algebraic on $(0, \infty)$ -- specifically, does $T(L)$ satisfy a nontrivial higher-order nonlinear polynomial differential equation $P(L, T, T', \dots, T^{(n)}) = 0$ ($n \ge 2$) or possess a closed-form representation involving the error function $\operatorname{erf}$ -- or is $T(L)$ differentially transcendental?

## Known

A Gaussian process implicit surface (GPIS) represents uncertain 3D geometry as the zero level set of a Gaussian random field $F \sim \mathcal{GP}(\mu, k)$ on $\mathbb{R}^{3}$. Along a unit-speed ray, the restricted process $X(t)$ for a centered, unit-variance stationary **Matern $5/2$** kernel has normalized autocorrelation function
$$r(u) = \left(1 + |u| + \frac{u^{2}}{3}\right) e^{-|u|}$$
in dimensionless distance units $u = \beta s$, with derivative variance $v^{2} = -r''(0) = 1/3$. The **ray transmittance** (persistence probability) over a segment of length $L > 0$ is
$$T(L) = \mathbb{P}\!\left[X(t) > 0 \text{ for all } t \in [0, L] \,\middle|\, X(0) > 0\right] = \mathbb{P}[N = 0],$$
where $N$ counts the zero crossings of $X$ on $[0, L]$.

A smooth function $f$ on an open interval is **differentially algebraic** if it satisfies a nontrivial polynomial differential equation $P(L, f(L), f'(L), \dots, f^{(n)}(L)) = 0$ for some integer $n \ge 0$ and nonzero polynomial $P$ (Rubel 1989). This class contains all elementary functions as well as the error function $\operatorname{erf}$, Bessel functions, and generalized hypergeometric functions, and is closed under arithmetic, composition, and integration.

In Appendices A and B of `arXiv:2612.37980` (with supporting proofs machine-checked in Lean 4), Seyb establishes sharp impossibility barriers for closed-form GPIS transmittance:
- **Squared-exponential and $\cosh(h/2)^{-\alpha}$ kernels** (Appendix B.1): For the squared-exponential kernel $e^{-h^{2}/2}$ and for $\cosh(h/2)^{-\alpha}$ with rational $\alpha > 0, \alpha \neq 1$, $T(L)$ is **not** differentially algebraic on any interval $(0, r)$.
- **Matern $5/2$ kernel** (Appendix B.2): Neither $T(L)$ nor $T'(L)$ agrees on any open interval with a regular elementary expression built from arithmetic, $\exp$, $\log$, and algebraic roots; moreover, $T(L)$ satisfies **no** linear ODE with polynomial coefficients of any order and **no** first-order polynomial differential equation $P(L, T, T') = 0$ (proved via Liouville's theorem and a square-root branch singularity near $L \approx -2.81$).

However, the Appendix B.2 obstruction stops at elementary functions, linear polynomial-coefficient ODEs, and first-order nonlinear polynomial ODEs, leaving open whether Matern $5/2$ transmittance $T(L)$ is differentially algebraic at higher order or expressible via the error function.

Primary source open-problem quote: > "A formula involving the error function or a higher-order nonlinear equation is not excluded, and whether one exists remains open."

## Sources

- [Unbiased Direct Transmittance Estimation for Gaussian Process Implicit Surfaces (arXiv:2612.37980)](https://arxiv.org/abs/2612.37980)
