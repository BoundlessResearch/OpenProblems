# Fixed-Height Exponential Tower Quantitative Bounds for the Multidimensional Polynomial Szemeredi Theorem

## Question

For every dimension $d \ge 1$, every $m \ge 1$, and every fixed tuple of integer-coefficient polynomial maps $P_{1}, \dots, P_{m} : \mathbb{Z} \to \mathbb{Z}^{d}$ with $P_{i}(0) = 0$, prove an explicit quantitative bound for the multidimensional polynomial Szemeredi theorem in which the threshold $N_{0}(\delta; P_{1}, \dots, P_{m})$ is bounded above by a tower of exponentials of fixed height $h = h(d, m, \deg P_{1}, \dots, \deg P_{m})$ in $1/\delta$ (equivalently, every subset $A \subseteq [N]^{d}$ avoiding nontrivial configurations $x, x + P_{1}(z), \dots, x + P_{m}(z)$ has density $|A|/N^{d} \le (\log^{(h)} N)^{-c}$ for some constant $c > 0$ and fixed $h \in \mathbb{N}$ depending only on $P_{1}, \dots, P_{m}$).

## Known

Let $d, m \ge 1$ be positive integers, and let $P_{1}, \dots, P_{m} : \mathbb{Z} \to \mathbb{Z}^{d}$ be fixed polynomial maps with integer coefficients satisfying $P_{i}(0) = 0$ for every $1 \le i \le m$. The multidimensional polynomial Szemeredi theorem of Bergelson and Leibman (1996) proves that for every density $\delta \in (0, 1]$, there exists $N_{0}(\delta) = N_{0}(\delta; P_{1}, \dots, P_{m})$ such that for every integer $N \ge N_{0}(\delta)$, every subset $A \subseteq [N]^{d}$ with $|A| \ge \delta N^{d}$ contains a nontrivial polynomial configuration
$$x,\; x + P_{1}(z),\; \dots,\; x + P_{m}(z)$$
for some $x \in \mathbb{Z}^{d}$ and positive integer $z \in \mathbb{Z}_{>0}$.

Because Bergelson and Leibman's proof uses ergodic theory, it yields no explicit quantitative dependence of $N_{0}(\delta)$ on $\delta$. In `arXiv:2612.12147v1`, Shao and Wijaya prove (**Theorem 1.1**) that for every fixed integer $k \ge 2$, any subset $A \subseteq [N]^{2}$ containing no corner $(x, y), (x + z^{k}, y), (x, y + z^{k})$ with $z \ge 1$ satisfies
$$|A| \le N^{2}\exp\bigl(-(\log\log\log N)^{c_{k}}\bigr)$$
for a constant $c_{k} > 0$ depending only on $k$ (the first bound of fixed exponential height for perfect-power corners, answering the integer case of Peluse 2024, Problem 3.17). Prior quantitative results also cover linear corners (Shkredov 2006; Jaber, Liu, Lovett, Ostuni, and Sawhney 2025), one-dimensional polynomial progressions with common difference $P(z)$ (Prendiville 2017; Altman and Sawhney 2025), and two-dimensional polynomial corners $(x, y), (x + P(z), y), (x, y + P(z))$ when $P$ has a simple integer root (Kravitz, Kuca, and Leng 2024). Nevertheless, for arbitrary families of zero-constant-term integer polynomial maps $P_{1}, \dots, P_{m} : \mathbb{Z} \to \mathbb{Z}^{d}$, no quantitative bound of fixed exponential tower height is known.

Primary source open-problem quote: > "Obtaining a decent quantitative bound, a bound for $N$ by a tower of exponentials of fixed height in $1/\delta$, remains open in general."

## Sources

- [Quantitative bounds for corners with a perfect-power difference (arXiv:2612.12147)](https://arxiv.org/abs/2612.12147)
