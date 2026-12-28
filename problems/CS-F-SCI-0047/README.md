# For generic order-4 tensors, is the moment-matrix block $\mathbf{A}^1$ of full column rank whenever it is tall?

## Question

Let $\varphi \in S^4\mathbb{C}^{n+1}$ be a generic symmetric order-$4$ tensor (equivalently, after dehomogenizing at $x_0 = 1$, an inhomogeneous polynomial of degree at most $4$ in $n$ variables $x_1,\dots,x_n$) of symmetric rank $r = \sum_{j=0}^{c}(n - j + 1)$ for an integer $1 \le c < n$ (note $E_1 = \emptyset$ when $c = n$). In the moment-matrix-extension algorithm of Shi, Lindberg, and Kileel (`arXiv:2506.22564v1`), one fixes the monomial basis
$$B = \{1, x_1,\dots,x_n, x_1^2,\dots,x_1 x_n,\dots, x_c^2,\dots,x_c x_n\}$$
of size $r$ and solves a linear system $\mathbf{A}Y = b$ arising from the Hankel/commutation (determinantal) relations on the moment matrix $\mathcal{H}_\varphi$ (Definitions 3.3–3.5 and Lemma 3.6 of `arXiv:2506.22564v1`, where $\mathcal{H}_{B,B}$ is already fully specified by $\varphi$ since $\deg(B) = 2$) for the degree-$5$ moment variables indexed by
$$Y = \{x^\gamma : |\gamma|=5,\; \gamma_{\mathcal{C}} \ge 2\}, \qquad \mathcal{C} := \{1,\dots,c\}, \quad \gamma_{\mathcal{C}} := \sum_{j=1}^c \gamma_j,$$
whose cardinality is
$$|Y| = \binom{c+4}{5} + (n-c)\binom{c+3}{4} + \binom{n-c+1}{2}\binom{c+2}{3} + \binom{n-c+2}{3}\binom{c+1}{2}.$$
The submatrix $\mathbf{A}^1 \in \mathbb{C}^{|E_1|\times|Y|}$ of $\mathbf{A}$ is formed from the subset of linear commutation/Hankel equations indexed by
$$E_1 = \{(x^\eta, x^\theta) : |\eta|=3,\; |\theta|=2,\; \eta_{\mathcal{C}} \ge 2,\; \theta_{\mathcal{C}} = 0\},$$
which has row count
$$|E_1| = \binom{n-c+1}{2}\!\left(\binom{c+2}{3} + (n-c)\binom{c+1}{2}\right).$$
A format $(n, r)$ is called *very efficient* if $\mathbf{A}^1$ is generically of full column rank (and *efficient* if the full coefficient matrix $\mathbf{A} \in \mathbb{C}^{|E|\times|Y|}$, which also includes equations $E_2$, is generically of full column rank). Is it true that for every $n$ and every $c \ge 1$ such that $\mathbf{A}^1$ is tall ($|E_1| \ge |Y|$), the matrix $\mathbf{A}^1$ has full column rank for a generic rank-$r$ symmetric tensor $\varphi \in S^4\mathbb{C}^{n+1}$ with $r = \sum_{j=0}^{c}(n - j + 1)$?

## Known

Shi, Lindberg, and Kileel ("Efficient Tensor Decomposition via Moment Matrix Extension", arXiv:2506.22564v1, June 2025) formulate this as part (1) of Conjecture 1 — stating that $(n, \sum_{j=0}^c (n-j+1))$ is a very efficient format whenever $|E_1| \ge |Y|$ — and write verbatim: "We note that (1) is equivalent to conjecturing that when $\mathbf{A}^1$ is tall it is full column rank." They emphasize that the conjecture is specifically for the $E_1$-block $\mathbf{A}^1$ and *not* for the full matrix $\mathbf{A}$ (which includes $E_2$ equations that can be linearly dependent; their supplementary code exhibits tall rank-deficient formats for $\mathbf{A}$, such as $(n, r) = (5, 16)$).

They prove the conjecture for $c = 1$ (corresponding to $r = 2n + 1$, the first regime beyond simultaneous diagonalization $r \le n + 1$), writing "The previous results prove the conjecture specifically for $c=1$", and provide "a computer-assisted proof verifying its correctness up to $n=17$" (checked for $n = 2,\dots,17$); the general case remains open. By Proposition 4.18, $|E_1| \ge |Y|$ holds asymptotically for $c = tn$ with any $t \in (0, t^*)$, where $t^* \approx 0.63297$, so an affirmative answer would certify specific identifiability on a dense subset of rank-$r$ tensors in $S^4\mathbb{C}^{n+1}$ and yield efficient decomposition up to $r = O(n^2)$ with an improved leading constant. Separate 2026 developments on Comon's conjecture concern symmetric versus ordinary tensor rank and do not affect this problem.

## Sources

- [Efficient Tensor Decomposition via Moment Matrix Extension](https://arxiv.org/abs/2506.22564v1)
