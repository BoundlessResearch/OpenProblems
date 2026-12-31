# Is Planted Dense Subgraph Detection Computationally Hard in the Edge-Query Regime n^2/k^2 << Q << n^3/k^3?

## Question

Fix constants $0 < q < p \le 1$. In the *queried planted dense subgraph detection problem* $\mathsf{QPDS}(n, k, p, q, \mathsf{Q})$, an algorithm has adaptive or non-adaptive edge-query access to an unknown $n$-vertex graph $G$ drawn either from the null Erdős–Rényi model $\mathcal{H}_0 : G \sim G(n, q)$ or from the alternative $\mathcal{H}_1 : G \sim G(n, k, p, q)$ in which a uniformly random subset of $k$ vertices has internal edge probability $p$ and all remaining pairs have edge probability $q$. After making at most $\mathsf{Q}$ edge queries, the algorithm outputs a decision in $\{0, 1\}$ with risk $\mathsf{R}(\mathcal{A}_n) := \mathbb{P}_{\mathcal{H}_0}(\mathcal{A}_n = 1) + \mathbb{P}_{\mathcal{H}_1}(\mathcal{A}_n = 0)$.

Consider the asymptotic regime $k = \Theta(n^\beta)$ with $\beta \in (1/2, 1)$ (so $k = \omega(\sqrt{n})$) and query budget $\mathsf{Q} = \Theta(n^\alpha)$ with $2 - 2\beta < \alpha < 3 - 3\beta$ (i.e., $n^2/k^2 \ll \mathsf{Q} \ll n^3/k^3$). Does there exist a randomized polynomial-time edge-query algorithm achieving vanishing detection risk $\mathsf{R}(\mathcal{A}_n) \to 0$ in this regime, or is detection computationally impossible there (conjectured)?

> "We then propose a polynomial-time algorithm which is able to detect the planted subgraph using $\mathsf{Q} = O(\frac{n^3}{k^3 \chi^2(p\|q)} \log^3 n)$ queries. We conjecture that in the leftover regime, where $\frac{n^2}{k^2} \ll \mathsf{Q} \ll \frac{n^3}{k^3}$ and $k = \omega(\sqrt{n})$, no polynomial-time algorithms exist."
> — Wasim Huleihel, Arya Mazumdar, and Soumyabrata Pal, *Random Subgraph Detection Using Queries* (`arXiv:2110.00744v5`, Abstract and Section 1.3; also conjectured for planted clique in Mardia–Alaoui–Montanari [MAC20]).

*(Staged prose-only: average-case randomized adaptive edge-query complexity over random graph ensembles $G(n, q)$ vs. $G(n, k, p, q)$ is an asymptotic average-case hardness conjecture that cannot be faithfully reduced to a standard worst-case decision language in Mathlib.)*

## Known

From the source abstract (arXiv:2110.00744):

> "The planted densest subgraph detection problem refers to the task of testing whether in a given (random) graph there is a subgraph that is unusually dense."


- Huleihel, Mazumdar, and Pal (`arXiv:2110.00744v5`, Theorem 1) determined the information-theoretic query threshold up to $\log^2(n/k)$ factors: detection is statistically impossible when $\mathsf{Q} < (2 - \varepsilon)\frac{n^2}{k^2 \chi^4(p\|q)}\log^2(n/k)$ and statistically possible (via an inefficient scan test) when $\mathsf{Q} \ge (2 + \varepsilon)\frac{n^2}{k^2 d_{\mathrm{KL}}^2(p\|q)}\log^2(n/k)$.
- For $k = \Omega(\sqrt{n \log n / \chi^2(p\|q)})$, a polynomial-time degree-based algorithm succeeds using $\mathsf{Q} = O(\frac{n^3}{k^3 \chi^2(p\|q)}\log^3 n)$ queries.
- For $k = o(\sqrt{n})$, even observing the full graph ($Q = \binom{n}{2}$) falls inside the classical Planted Clique / Planted Dense Subgraph hardness barrier.
- In the intermediate regime $k = \omega(\sqrt{n})$ and $n^2/k^2 \ll \mathsf{Q} \ll n^3/k^3$, detection is information-theoretically feasible yet no polynomial-time algorithm (nor a reduction from Planted Clique) is known.

## Sources

- Wasim Huleihel, Arya Mazumdar, and Soumyabrata Pal, *Random Subgraph Detection Using Queries*, `arXiv:2110.00744v5` [cs.DS], May 2024, https://arxiv.org/abs/2110.00744.
