# Subexponential-Time (2^{o(n)}) Solvability of k-CNF SAT for All k = o(sqrt(log n))

## Question

Can $k$-CNF Satisfiability ($k$-CNF SAT) on $n$ variables be solved deterministically in subexponential time $2^{o(n)} \cdot \mathrm{poly}(|F|)$ for every clause-width function $k = k(n) = o(\sqrt{\log n})$?

## Known

From the source abstract (arXiv:2612.05927):

> "We give subexponential-time algorithms for $k$-Set Cover and Hamiltonicity."


Koana, Kumabe, and Nederlof (arXiv:2612.05927v2, Dec 2026) prove that $k$-Set Cover over an $n$-element universe is solvable deterministically in $2^{O(k n \log\log n / \sqrt{\log n})} \cdot \mathrm{poly}(|\mathcal{F}|)$ time and polynomial space via container sparsification and Boolean tensor network contraction (Theorem 1.1), running in $2^{o(n)} \cdot \mathrm{poly}(|\mathcal{F}|)$ time for all $k = o(\sqrt{\log n})$ (extended to $k = o(\log n)$ in concurrent work by Chen, Mao, and Zhang, arXiv:2612.05587).

These $k$-Set Cover algorithms rely on the October 2026 preprints by OpenAI (*The Exponential Time Hypothesis is False*) and Anthropic (*A $2^{o(n)}$ Time Algorithm for 3-SAT*, Hexagon 2610.00577v1), whose algorithms are still undergoing external expert verification. Even assuming those October 2026 subexponential 3-SAT / sparse CSP algorithms, sparsification plus reduction for $k$-CNF SAT currently yields $2^{o(n)}$ time only up to $k = o((\log n)^{1/4}/\sqrt{\log\log n})$, leaving $k = o(\sqrt{\log n})$ open.

## Sources

- Tomohiro Koana, Soh Kumabe, and Jesper Nederlof, *Subexponential-Time Algorithms for $k$-Set Cover and Hamiltonicity via Containers*, arXiv:2612.05927v2 (Dec 2026), Section 1, https://arxiv.org/abs/2612.05927
- Lin Chen, Yuchen Mao, and Guochuan Zhang, *Refuting the Set Cover Conjecture via Decision Sparsification*, arXiv:2612.05587v1 (Dec 2026), https://arxiv.org/abs/2612.05587
