# Strict Separation of Weak vs. Strong k-Memory Models in the Huge Object Model

## Question

In the Huge Object model of distribution property testing (Goldreich and Ron, 2022), an algorithm receives $s$ independent samples drawn from an unknown distribution $P \in \mathcal{D}(\{0,1\}^n)$ and may adaptively query individual bits $(i, j) \in \{1, \dots, s\} \times \{1, \dots, n\}$ up to total query complexity $q$. A property $\mathcal{P} = \langle \mathcal{P}_n \rangle_{n \ge 1}$ is $\varepsilon$-testable if the tester accepts every $P \in \mathcal{P}_n$ with probability $> 2/3$ and rejects every $P$ with earth mover's distance $d_{\mathrm{EMD}}(P, \mathcal{P}_n) > \varepsilon$ (under normalized Hamming distance on $\{0,1\}^n$) with probability $> 2/3$.

Adar and Fischer (`LIPIcs.APPROX-RANDOM.2024.45` / `arXiv:2306.16129v2`, Definitions 2.14–2.15) define two bounded-memory streaming restrictions for $k \ge 1$:
- **Weak $k$-memory**: at any non-root node querying sample $i$, every ancestor query $(i', j')$ satisfies $i' - k < i$ (a sliding window of the $k$ most recent samples).
- **Strong $k$-memory**: each internal node $u$ maintains a memory set $M(u) \subseteq \{1, \dots, s\}$ of size $|M(u)| \le k$ containing its queried sample, such that any forgotten sample ($i \in M(u)$, $i \notin M(v)$ at child $v$) can never be recalled at any descendant of $v$.

**Open Problem (`LIPIcs.APPROX-RANDOM.2024.45` / `arXiv:2306.16129v2`, Section 3 "Remaining open problems"):** *"It is an open problem whether the weak k-memory model is indeed strictly weaker than the strong k-memory model (for the same k)."*

## Known

From the source abstract (arXiv:2306.16129):

> "The Huge Object model for distribution testing, first defined by Goldreich and Ron in 2022, combines the features of classical string testing and distribution testing."


- For $k = 1$, the weak $1$-memory and strong $1$-memory models coincide with the forward-only adaptive model (`arXiv:2306.16129v2`, Section 3).
- For every fixed $k \ge 2$, Adar and Fischer prove an exponential separation between weak $k$-memory and strong $(k - 1)$-memory: there exists a $k$-ary parity property $\mathcal{P}_k$ over $\{0,1\}^n$ with a one-sided weak $k$-memory $\varepsilon$-test using $O(\mathrm{poly}(\varepsilon^{-1}) \log n)$ queries for every $\varepsilon > 0$, whereas for some $\varepsilon_k = \Theta(1/k)$, any two-sided strong $(k - 1)$-memory $\varepsilon_k$-test requires $\Omega(\mathrm{poly}(n))$ queries (Theorems 7.4 and 8.9).
- Whether dropping adaptively chosen past samples (strong $k$-memory) strictly beats the FIFO sliding window of the $k$ most recent samples (weak $k$-memory) at the *same* parameter $k \ge 2$—and whether any separation is exponential—remains open.

## Sources

- Tomer Adar and Eldar Fischer, "Refining the Adaptivity Notion in the Huge Object Model", *Approximation, Randomization, and Combinatorial Optimization. Algorithms and Techniques (APPROX/RANDOM 2024)*, LIPIcs Vol. 317, pp. 45:1–45:16, [doi:10.4230/LIPIcs.APPROX/RANDOM.2024.45](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.45); full version [arXiv:2306.16129v2](https://arxiv.org/abs/2306.16129), Sections 2–3.
