# Arnold's strong gradient conjecture: does the unit tangent $\dot x(t)/|\dot x(t)|$ of a convergent gradient trajectory of a real-analytic function have a limit?

## Question

Let $f$ be real analytic in a neighbourhood of a point $x_\infty\in\mathbb R^n$, $n\ge2$, and let $x:[0,\infty)\to\mathbb R^n$ solve $\dot x(t)=-\nabla f(x(t))$ with $\nabla f(x(t))\neq0$ for all $t$ and $x(t)\to x_\infty$ as $t\to\infty$. Must the unit tangent $\dot x(t)/|\dot x(t)|=-\nabla f(x(t))/|\nabla f(x(t))|$ converge as $t\to\infty$?

## Known

Thom's gradient conjecture (the secants $(x(t)-x_\infty)/|x(t)-x_\infty|$ converge) was proved by K. Kurdyka, T. Mostowski and A. Parusiński (Proof of the gradient conjecture of R. Thom, arXiv:math/9906212, Annals of Mathematics 152 (2000)), who showed that the radial projection of the trajectory on the unit sphere has finite length. Arnold's stronger version, convergence of the unit tangent, implies Thom's. B. Choi and P.-K. Hung (Thom's gradient conjecture for nonlinear evolution equations, arXiv:2405.17510v3, §1) write: "However, a stronger conjecture by Arnold [Arn04], concerning the convergence of the gradient $\dot x(t)/|\dot x(t)|$, remains open", citing Arnold's Problems (2004); they note that both conjectures can fail for non-analytic potentials. Special cases are known for the arrival time of mean curvature flow: T. H. Colding and W. P. Minicozzi (Arnold-Thom gradient conjecture for the arrival time, arXiv:1712.05381) prove Thom's and Arnold's conjectures for $C^2$ solutions of the degenerate elliptic level-set equation of mean curvature flow, and T.-K. Lee and J. Zhu (arXiv:2405.19064) treat arrival times of flows with neck or nondegenerate cylindrical singularities. Recent work on the gradient conjecture (for example arXiv:2610.29211 on definable potentials at infinity) concerns secants, not tangents. We found no source that settles the planar case $n=2$ of Arnold's version separately. arXiv searches (abstracts gradient conjecture with Arnold; titles gradient conjecture; abstracts strong gradient conjecture) and a web search in December 2026 found no resolution, and neither the OpenAI release nor the Valency list claims it. The Lean statement requires $f$ analytic on all of $\mathbb R^n$, a special case of the local conjecture that is still open (it contains all polynomials).

## Sources

- [Thom's gradient conjecture for nonlinear evolution equations](https://arxiv.org/abs/2405.17510)
- [Proof of the gradient conjecture of R. Thom](https://arxiv.org/abs/math/9906212)
- [Arnold-Thom gradient conjecture for the arrival time](https://arxiv.org/abs/1712.05381)
- [Arnold-Thom conjecture for the arrival time of surfaces](https://arxiv.org/abs/2405.19064)
