# Exact Exponential Base of Fooling-Set Bounds in Adversarial Half-Duplex Communication

## Question

Let $D_a^{\mathrm{hd}}(f)$ denote the deterministic half-duplex communication complexity of a total function $f : X \times Y \to Z$ in the model with a malicious adversary (who resolves every simultaneous send/send or receive/receive round adversarially). A subset $F \subseteq X \times Y$ is a fooling set for $f$ if all pairs $(x, y) \in F$ share the same function value $f(x, y) = z$, while for any two distinct pairs $(x_1, y_1), (x_2, y_2) \in F$, at least one of $f(x_1, y_2) \neq z$ or $f(x_2, y_1) \neq z$ holds.

What is the smallest constant $c > 1$ such that every fooling set $F$ of every function $f : X \times Y \to Z$ satisfies
$$|F| \le c^{D_a^{\mathrm{hd}}(f)}$$
(equivalently, $D_a^{\mathrm{hd}}(f) \ge \log_c |F|$ without additive constants, since taking $n$-fold direct products $f^{\times n}$ eliminates any multiplicative $O(1)$ factor)?

## Known

- Unlike classical two-party deterministic communication complexity $D(f) \ge \log_2 |F|$, the adversary half-duplex complexity $D_a^{\mathrm{hd}}(f)$ can be strictly smaller than $\log_2 |F|$: Dektiarev (`arXiv:2612.14026v1`, December 2026, Theorem 1) constructs an explicit family of functions admitting fooling sets of size $|F|$ with $D_a^{\mathrm{hd}}(f) \le \log_{\sqrt{5}} |F| + O(1)$, establishing $c \ge \sqrt{5} \approx 2.236$.
- Theorem 2 of `arXiv:2612.14026v1` proves the general upper bound $|F| \le (29/12)^{D_a^{\mathrm{hd}}(f)}$ for all functions $f$ and all fooling sets $F$, pinning the optimal base to $c \in [\sqrt{5}, 29/12]$ ($2.236 \lesssim c \le 2.4167$).
- Proposition 4.2 of `arXiv:2612.14026v1` exhibits a barrier showing that purely graph-theoretic upper bounds via the independent-set / outcome-confusability graph cannot go below $12^{1/3} \approx 2.289 > \sqrt{5}$.
- For *ordered* fooling sets, Dektiarev (`arXiv:2612.04697v1`, December 2026) proves the sharp bound $D_a^{\mathrm{hd}}(f) \ge \log_2 |F|$, leaving the exact optimal base $c \in [\sqrt{5}, 29/12]$ for general unordered fooling sets open.

In the primary source ([arXiv:2612.14026](https://arxiv.org/abs/2612.14026)), the authors state verbatim: "Encoding inputs in binary yields $h_m : \{0, 1\}^m \times \{0, 1\}^m \to \{0, 1\}$ ($m \ge 3$) with $D(h_m) \ge m - 2$ and $D^{\mathrm{hd}}_a(h_m) \le (2/\log_2 5)m + 2$, answering Open Problem 3 of Hoover et al."

## Sources

- Mikhail Dektiarev (2026), *Fooling Sets in Half-Duplex Communication with an Adversary: A Linear Separation and an Upper Bound* ([arXiv:2612.14026v1](https://arxiv.org/abs/2612.14026)), Abstract, Theorems 1–2, Proposition 4.2, and Section 5, Open Question 2.
- Mikhail Dektiarev (2026), *Tight Half-Duplex Communication Bounds with Adversary* ([arXiv:2612.04697v1](https://arxiv.org/abs/2612.04697)).
