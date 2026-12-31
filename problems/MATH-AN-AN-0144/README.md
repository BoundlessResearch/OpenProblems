# Jacobian Sign Change for Sobolev Homeomorphisms in W^{1, [n/2]} for n >= 4

## Question

Let $\Omega \subset \mathbb{R}^n$ be a connected open domain with $n \ge 4$, and let $f \in W^{1, \lfloor n/2 \rfloor}_{\mathrm{loc}}(\Omega, \mathbb{R}^n)$ be a homeomorphism. Can the weak Jacobian $J_f = \det Df$ change sign on $\Omega$—that is, can both $\{x \in \Omega : J_f(x) > 0\}$ and $\{x \in \Omega : J_f(x) < 0\}$ have positive $n$-dimensional Lebesgue measure?

## Known

From the source abstract (arXiv:1812.11888):

> "We investigate a known problem whether a Sobolev homeomorphism between domains in $\mathbb{R}^n$ can change sign of the Jacobian."


- When $n = 2$ (with $p \ge 1$), $n = 3$ (with $p \ge 1$), or $n \ge 4$ with $p > \lfloor n/2 \rfloor$, any Sobolev homeomorphism $f \in W^{1,p}_{\mathrm{loc}}(\Omega, \mathbb{R}^n)$ cannot have its Jacobian change sign: either $J_f \ge 0$ a.e. or $J_f \le 0$ a.e. (Hencl and Malý, 2010).
- Conversely, for $n \ge 4$ and every $1 \le p < \lfloor n/2 \rfloor$, there exist homeomorphisms $f \in W^{1,p}((-1,1)^n, \mathbb{R}^n)$ (even satisfying the Lusin $(N)$ condition) whose Jacobian is positive on a set of positive measure and negative on a set of positive measure (Hencl and Vejnar, 2016 for $p=1$; Campbell, Hencl, and Tengvall, 2018 for $1 \le p < \lfloor n/2 \rfloor$).
- Goldstein and Hajłasz (`arXiv:1812.11888v2`, *Calculus of Variations and Partial Differential Equations* 58, 2019, Art. 122) leave only the borderline exponent $p = \lfloor n/2 \rfloor$ ($n \ge 4$) open (`Question 1`), proving $J_f \ge 0$ a.e. for a sense-preserving homeomorphism under the additional assumptions that $f^{-1} \in W^{1, n - \lfloor n/2 \rfloor - 1}$ and either $f$ is Hölder continuous on almost all $\lfloor n/2 \rfloor$-spheres or $f^{-1}$ is Hölder continuous on almost all $(n - \lfloor n/2 \rfloor - 1)$-spheres.
- Hencl's February 2025 survey (`arXiv:2502.01336v1`, Open problem 9) confirms that the general $p = \lfloor n/2 \rfloor$ ($n \ge 4$) borderline case remains open. (Recent 2025–2026 results establish $L^1_{\mathrm{loc}}$ Jacobian convergence for $p > n - 1$ and sign preservation for $BV$ homeomorphisms in dimension $n = 3$ only.)

## Sources

- Paweł Goldstein and Piotr Hajłasz (2019), *Jacobians of $W^{1,p}$ homeomorphisms, case $p = [n/2]$*, *Calculus of Variations and Partial Differential Equations* 58(4), Art. 122, 28 pp. ([arXiv:1812.11888v2](https://arxiv.org/abs/1812.11888)), Abstract and Section 1, Question 1.
- Stanislav Hencl (2025), *Ball-Evans approximation problem: recent progress and open problems* ([arXiv:2502.01336v1](https://arxiv.org/abs/2502.01336)), Open problem 9.
- Stanislav Hencl and Jan Malý (2020), *A sense preserving Sobolev homeomorphism with negative Jacobian almost everywhere* ([arXiv:2003.03214v1](https://arxiv.org/abs/2003.03214)).
- Jakub Petr (2026), *Jacobians of BV homeomorphisms and their weak-* limits* ([arXiv:2609.11502v1](https://arxiv.org/abs/2609.11502)).
