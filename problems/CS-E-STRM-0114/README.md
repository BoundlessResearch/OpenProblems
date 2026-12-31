# Deterministic Streaming Space Lower Bound Omega(k log(n/k)) for Identity-Only Heavy Hitters

## Question

Prove or disprove: for integers $n, U, k$ satisfying $\min\{n, U\} \gg k \ge 2$, computing $\mathsf{HeavyHitters}[n, U, k]$ **without outputting frequency estimates** $\tilde{f}_1, \dots, \tilde{f}_k$—that is, reading a stream $\mathbf{x} \in [U]^n$ in one pass and outputting a list of $k$ elements $\{u_1, \dots, u_k\} \subseteq [U]$ guaranteed to contain every $u \in [U]$ appearing at least $n/k$ times in $\mathbf{x}$—requires $\Omega(k \log(n/k))$ bits of space in the deterministic worst-case streaming (read-once branching program) model.

## Known

From the source abstract (arXiv:2406.12149):

> "We study the streaming complexity of $k$-counter approximate counting."


- The deterministic Misra–Gries algorithm (1982) solves the full $\mathsf{HeavyHitters}[n, U, k]$ problem (returning both heavy-hitter identities and additive-$n/k$ frequency estimates) using $\mathcal{O}(k(\log(n/k) + \log(U/k)))$ bits of space.
- Wang (SODA 2025 Best Student Paper / ACM TALG 2026 / arXiv:2406.12149v1) resolved the space complexity of deterministic $k$-counter approximate counting via a novel potential function on read-once branching programs (ROBPs), proving a tight $\Omega(k \log(n/k))$ bit lower bound.
- Using this approximate counting lower bound, Wang proved an optimal $\Omega(k(\log(n/k) + \log(U/k)))$ bit lower bound for full $\mathsf{HeavyHitters}[n, U, k]$ when frequency estimates $\tilde{f}_1, \dots, \tilde{f}_k$ must also be output, whereas the $\Omega(k \log(U/k))$ term already holds for identities alone by counting subsets of size $\lfloor n / \lceil n/k \rceil \rfloor$.
- When $n \gg U$ and only the candidate list $\{u_1, \dots, u_k\}$ is required without frequency estimates, Wang's reduction to $k$-counter approximate counting no longer applies, leaving Open Problem 7.3 unresolved.

## Sources

- Yichuan Wang, *Tight Streaming Lower Bounds for Deterministic Approximate Counting*, SODA 2025 / ACM Transactions on Algorithms (2026) / arXiv:2406.12149v1, Section 7.1, Open Problem 7.3: https://arxiv.org/abs/2406.12149
