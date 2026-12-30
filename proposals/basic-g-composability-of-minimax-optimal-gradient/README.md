# Basic g-Composability of Minimax-Optimal Gradient-Norm Stepsize Schedules for Smooth Convex Gradient Descent

## Question

For each step budget $n$ and initial suboptimality bound $\delta > 0$, let $\mathfrak{F}_{1,\delta}$ be the class of all pairs $(f, x_0)$ where $f : \mathbb{R}^d \to \mathbb{R}$ is $1$-smooth and convex with minimizer $x_\star$ satisfying $f(x_0) - f(x_\star) \le \delta$, and let $x_n$ be produced by $n$ steps of gradient descent $x_{k+1} = x_k - h_k \nabla f(x_k)$ with stepsize schedule $h \in \mathbb{R}^n$.

Is every minimax-optimal stepsize schedule solving
$$\min_{h \in \mathbb{R}^n} \max_{(f, x_0) \in \mathfrak{F}_{1,\delta}} \frac{1}{2} \|\nabla f(x_n)\|^2$$
necessarily basic and $g$-composable (that is, generated inductively from the empty schedule `[]` of rate $1$ via $g$-joins $b \triangleleft a = [b, \mu(\alpha, \beta), a]$ using basic $s$-composable right blocks $a$)?

## Known

- Grimmer, Shu, and Wang (`arXiv:2410.16249v2`, Definitions 1–3, Theorems 1–3) define $f$-composable, $g$-composable, and $s$-composable stepsize schedules via coupled quadratic and Huber performance-estimation worst-case guarantees and show how $s$-joins $a \Join b$ and $g$-joins $b \triangleleft a$ construct accelerated schedules of any length $n$ achieving $O(n^{-p})$ convergence rates.
- In Section 4, Grimmer, Shu, and Wang conjecture both that minimax-optimal objective-gap schedules (under initial distance $\|x_0 - x_\star\| \le R$) are basic $f$-composable (Conjecture 1) and that minimax-optimal gradient-norm schedules (under initial suboptimality $f(x_0) - f(x_\star) \le \delta$) are basic $g$-composable (Conjecture 2, with duality between $f$-joins and $g$-joins proved in Section 6).
- Recent 2026 papers (`arXiv:2609.11784v1` by Zhao and `arXiv:2609.13765v2` by Chikhi, September 2026) prove $s$-composability of the optimal *constant* stepsize schedule from Example 2 of `arXiv:2410.16249v2` (and resolve Taylor, Hendrickx, and Glineur's 2017 Conjecture 3 on optimal constant stepsizes), while `arXiv:2608.10418v1` proves an $\Omega(T^{-1.9319})$ lower bound for objective-gap schedules; neither resolves minimax optimality of basic $g$-composable schedules across all $h \in \mathbb{R}^n$ in Conjecture 2.

In the primary source ([arXiv:2410.16249](https://arxiv.org/abs/2410.16249)), the authors state verbatim: "We conjecture these schedules are in fact minimax (information theoretic) optimal."

## Sources

- Benjamin Grimmer, Kevin Shu, and Alex L. Wang (2025), *Composing Optimized Stepsize Schedules for Gradient Descent* ([arXiv:2410.16249v2](https://arxiv.org/abs/2410.16249)), Section 4, Conjecture 2.
- Jinze Zhao (2026), *Constant Steps Are s-Composable: An Exact Interpolation Certificate for Gradient Descent* ([arXiv:2609.11784v1](https://arxiv.org/abs/2609.11784)).
- Salah R. Chikhi (2026), *Last-Iterate Performance of Gradient Descent and Relaxed Proximal Point via $s$-Composability* ([arXiv:2609.13765v2](https://arxiv.org/abs/2609.13765)).
