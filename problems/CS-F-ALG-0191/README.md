# Tight Expected Query-Complexity Lower Bound for Noisy Binary Search with Arbitrary Noise Parameter

## Question

In **noisy binary search**, an adaptive algorithm searches for an unknown target element $v^* \in \{v_1 < \dots < v_n\}$ by issuing comparison queries of the form "$v^* < v_j$?", where each query independently returns the wrong answer with flip probability $p \in (0, 1/2)$. The algorithm must identify $v^*$ with success probability at least $1 - \delta$. Let $I(p) = 1 + p \log_2 p + (1 - p) \log_2(1 - p)$ be the binary symmetric channel capacity.

For *constant* $p \in (0, 1/2)$, Gu and Xu (`arXiv:2302.12440`, Theorem 3 & Theorem 4) prove matching expected query-complexity bounds with sharp leading constants in both $n$ and $\delta$:
$$(1 \pm o(1))\left((1 - \delta)\frac{\log_2 n}{I(p)} + \frac{2\log_2(1/\delta)}{(1 - 2p)\log_2\bigl((1-p)/p\bigr)}\right)$$
(cited in Dereniowski, Łukasiewicz, and Uznański as $(1 - o(1))\bigl((1 - \delta)\frac{\log_2 n}{I(p)} + \frac{\log_2(1/\delta)}{(1-2p)\log((1-p)/p)}\bigr)$ up to log-base scaling). However, Gu and Xu explicitly assume $p$ remains constant as $n \to \infty$ (`arXiv:2302.12440`, Section 6 "Varying $p$"), noting obstacles when $p \to 1/2$ (e.g., $I(p) = n^{-\Omega(1)}$) or $p \to 0$.

**Open Problem (`LIPIcs.STACS.2025.29`, Section 1.3.4, p. 29:6):** Can the sharp Gu–Xu expected query-complexity lower bound for noisy binary search (with tight dependence on both $n$ and $\delta$) be proved for an arbitrary noise parameter $p \in (0, 1/2)$ depending on $n$ and $\delta$?

## Known

- Burnashev and Zigangirov (1974) and Ben-Or and Hassidim (2008) establish an expected query lower bound of $(1 - \delta)\frac{\log_2 n - 10}{I(p)}$ (or $(1-\delta)\frac{\lg(n-2)-1}{I(p)}$ via Fano's inequality) for arbitrary $p \in (0, 1/2)$, which lacks the sharp $\frac{\log(1/\delta)}{(1-2p)\log((1-p)/p)}$ term when $\delta = n^{-\Omega(1)}$ or constant-factor tightness in $(1-\delta)\log n / I(p) + 2\log(1/\delta)/((1-2p)\log((1-p)/p))$.
- For expected queries over the full range of $p \in (0, 1/2)$, Dereniowski, Łukasiewicz, and Uznański (`LIPIcs.STACS.2025.29`, Theorem 4 / `arXiv:2107.05753v2`) give an upper bound of $\frac{1}{I(p)}\bigl(\log_2 n + O(\log\log n) + O(\log \delta^{-1})\bigr)$.
- Gretta and Price (`arXiv:2311.00840`, ICALP 2024, Theorems 1.1–1.4) obtain a sharp strong converse $(1 - \gamma)\frac{\lg n}{C_{\tau,\varepsilon}}$ in the *worst-case* query setting for $\varepsilon \gg n^{-1/4}$, but for *expected* queries their weak converse (Theorem 1.4) yields only $(1-\delta)\frac{\lg(n-2)-1}{C_{\tau,\varepsilon}}$ without closing Gu and Xu's constant-$p$ assumption on the combined $(n, \delta)$ bound.

In the primary source ([arXiv:2107.05753](https://arxiv.org/abs/2107.05753)), the authors state verbatim: "This work considers the problem of the noisy binary search in a sorted array."

## Sources

- Dariusz Dereniowski, Aleksander Łukasiewicz, and Przemysław Uznański, "Noisy (Binary) Searching: Simple, Fast and Correct", *42nd International Symposium on Theoretical Aspects of Computer Science (STACS 2025)*, LIPIcs Vol. 327, Article 29, pp. 29:1–29:18, [DOI:10.4230/LIPIcs.STACS.2025.29](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2025.29) ([arXiv:2107.05753](https://arxiv.org/abs/2107.05753)), Section 1.3.4.
- Yuzhou Gu and Yinzhan Xu, "Optimal Bounds for Noisy Sorting", *STOC 2023*, [arXiv:2302.12440](https://arxiv.org/abs/2302.12440), Theorems 3–4 and Section 6.
- Lucas Gretta and Eric Price, "Sharp Bounds for Noisy Binary Search with Monotonic Probabilities", *ICALP 2024*, [arXiv:2311.00840](https://arxiv.org/abs/2311.00840), Section 1.
