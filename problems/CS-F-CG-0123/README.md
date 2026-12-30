# Fixed-Parameter Tractability of the Parameterized Middle Curve Problem

## Question

Given a set $\mathcal{P} = \{P_1, \dots, P_n\}$ of $n$ polygonal curves in $\mathbb{R}^d$ (each of complexity at most $m$), a distance threshold $\delta \ge 0$, and an integer complexity bound $\ell \in \mathbb{N}$, a **middle curve** of complexity at most $\ell$ at discrete (or continuous) Fréchet distance $\delta$ to $\mathcal{P}$ is a polygonal curve $M = \langle m_1, \dots, m_r \rangle$ ($1 \le r \le \ell$) whose vertices are restricted to the input curve vertices,
$$m_i \in \bigcup_{P_j \in \mathcal{P}} V(P_j) \qquad (1 \le i \le r),$$
satisfying $\max_{P_j \in \mathcal{P}} d_{dF}(M, P_j) \le \delta$ (and analogously for the ordered and restricted middle-curve variants).

**Open Problem (`arXiv:2001.10298v1`, Section 5, p. 11):** Is the **Parameterized Middle Curve** problem—parameterized by the target middle-curve complexity $\ell$—fixed-parameter tractable ($\mathrm{FPT}$)?

## Known

- When $\ell$ is unbounded, Buchin, Funk, and Krivošija (`arXiv:2001.10298v1`, Theorem 6) proved that all three variants (unordered, ordered, and restricted middle curve) are $\mathrm{NP}$-complete for both discrete and continuous Fréchet distance (already in $d = 1$), and $\mathrm{W}[1]$-hard when parameterized by the number of input curves $n$ (Theorem 7).
- Fixing $\ell$, brute-force enumeration over all $\ell$-tuples of vertices from $\bigcup_{P \in \mathcal{P}} V(P)$ yields an $\mathrm{XP}$ algorithm running in $O\bigl((mn)^\ell m\ell \log(m\ell)\bigr)$ time (`arXiv:2001.10298v1`, Section 4).
- Using the $(k, \ell)$-center approximation algorithm of Buchin et al. (2019), Buchin, Funk, and Krivošija (`arXiv:2001.10298v1`, Theorem 9) gave a $(2 + \varepsilon)$-approximation algorithm for the optimization version under discrete Fréchet distance in $\mathrm{FPT}$ time $O\bigl(((c\ell)^\ell + \log(\ell+n))\ell mn\bigr)$ with $c = (\frac{4\sqrt{d}}{\varepsilon} + 1)^d$, while exact $\mathrm{FPT}$ solvability parameterized by $\ell$ remains open.

In the primary source ([arXiv:2001.10298](https://arxiv.org/abs/2001.10298)), the authors state verbatim: "Here we study the computational complexity of this problem: we show that it is NP-complete and give approximation algorithms."

## Sources

- Maike Buchin, Nicole Funk, and Amer Krivošija, "On the complexity of the middle curve problem", [arXiv:2001.10298v1](https://arxiv.org/abs/2001.10298), Jan 28, 2020, Sections 2–5.
