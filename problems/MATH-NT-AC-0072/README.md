# Asymptotic Size Saving for B_h Sets in F_p Avoiding Translation-Invariant Linear Equations with More Than 2h Variables

## Question

For every integer $h \ge 3$ and every translation-invariant linear equation $E : \sum_{i=1}^{k} c_{i} x_{i} = 0$ with $k > 2h$ variables and nonzero integer coefficients summing to zero, determine whether every $B_{h}$ set $S \subseteq \mathbb{F}_{p}$ avoiding pairwise distinct solutions to $E$ must satisfy
$$|S| = o_{E,h}(p^{1/h}) \quad \text{as } p \to \infty,$$
or construct a translation-invariant equation $E$ with $k > 2h$ variables and an infinite sequence of primes $p$ with $E$-free $B_{h}$ sets $S \subseteq \mathbb{F}_{p}$ of size $\Omega_{E,h}(p^{1/h})$.

## Known

Let $p$ be a prime and let $h \ge 2$ be an integer. A subset $S \subseteq \mathbb{F}_{p}$ is a **$B_{h}$ set** if all $h$-fold sums $s_{1} + \dots + s_{h}$ with $s_{1}, \dots, s_{h} \in S$ are distinct up to permutation of the summands. Let $C_{h} = (\lfloor h/2 \rfloor! \, \lceil h/2 \rceil!)^{1/h}$, so that every $B_{h}$ set in $\mathbb{F}_{p}$ satisfies $|S| \le (C_{h} + o(1)) p^{1/h}$. A homogeneous linear equation $E : c_{1} x_{1} + \dots + c_{k} x_{k} = 0$ with nonzero integer coefficients $c_{1}, \dots, c_{k} \in \mathbb{Z} \setminus \{0\}$ is **translation-invariant** if $\sum_{i=1}^{k} c_{i} = 0$. A set $S \subseteq \mathbb{F}_{p}$ is said to **avoid** $E$ if there is no tuple $(x_{1}, \dots, x_{k}) \in S^{k}$ of pairwise distinct elements satisfying $\sum_{i=1}^{k} c_{i} x_{i} = 0$ in $\mathbb{F}_{p}$.

In `arXiv:2606.30767v1`, Tung establishes a Fourier pseudorandomness bound for extremal $B_{h}$ sets in $\mathbb{F}_{p}$ (Proposition 1.4: $|\widehat{S}(\xi)|^{h} \le C_{h}^{h} p - |S|^{h} + O_{h}(|S|^{h-1})$ for $\xi \neq 0$) and uses it to prove Theorem 1.3: for every $h \ge 3$ and every linear equation $E$ in $k > 2h$ variables, any $B_{h}$ set $S \subseteq \mathbb{F}_{p}$ avoiding pairwise distinct solutions to $E$ obeys a constant-factor saving $|S| \le (D_{h,k} + o(1)) p^{1/h}$ for an explicit $0 < D_{h,k} < C_{h}$. Furthermore, Theorem 1.6 achieves a full asymptotic saving $|S| = o(p^{1/h})$ when $E$ is a translation-invariant $h$-subdivision with $k \ge 3h$. Whether a full asymptotic saving $|S| = o(p^{1/h})$ holds for every translation-invariant linear equation in more than $2h$ variables remains open.

Primary source open-problem quote: > "Second, for $h \ge 3$, it would be interesting to know if forbidding an arbitrary translation-invariant equation with more than $2h$ variables forces a $B_{h}$ set in $\mathbb{F}_{p}$ to have size $o(p^{1/h})$."

## Sources

- [Linear equations and chromatic thresholds in $B_h$ sets (arXiv:2606.30767)](https://arxiv.org/abs/2606.30767)
