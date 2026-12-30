# Complexity Growth Rate of Smooth Words Over Binary Alphabets

## Question

Let $\mathpzc{A} = \{a, b\}$ be a binary integer alphabet with $1 \le a < b$. A word $w \in \mathpzc{A}^*$ decomposes uniquely into maximal constant runs $a_1^{p_1} a_2^{p_2} \cdots a_m^{p_m}$. It belongs to $\mathcal{C}_f^1(a,b)$ if $1 \le p_1, p_m \le b$ and $p_2, \dots, p_{m-1} \in \{a, b\}$. Its finite derivative (`arXiv:2603.10733v6`, Definition 1.7) is
$$\mathcal{D}_f(a_1^{p_1} \cdots a_m^{p_m}) = \operatorname{cut}(p_1)\,p_2\cdots p_{m-1}\,\operatorname{cut}(p_m), \qquad \operatorname{cut}(p) = \begin{cases} \varepsilon & \text{if } 1 \le p \le a, \\ b & \text{if } a < p \le b, \end{cases}$$
where $\mathcal{D}_f(a_1^{p_1}) = \operatorname{cut}(p_1)$ for a single run. A word $w$ is *smooth* ($w \in \mathcal{C}_f^\infty$) iff $\mathcal{D}_f^d(w) \in \mathcal{C}_f^1$ for every $d \ge 0$, and $p_{\mathcal{C}_f^\infty}(n)$ counts the smooth words of length $n$.

Does $p_{\mathcal{C}_f^\infty}(n)$ satisfy **Conjecture 1.2** (`arXiv:2603.10733v6`, generalizing Dekking and Sing):
$$p_{\mathcal{C}_f^\infty}(n) = \Theta\!\left(n^{\rho}\right), \qquad \rho := \frac{\log(a + b)}{\log\!\left(\frac{a + b}{2}\right)}$$
over every binary alphabet $\{a, b\}$ ($1 \le a < b$)?

## Known

- **Solved for even alphabets (`arXiv:2603.10733v6`, Corollary 1.3 & Theorem 1.6):** Julien Cassaigne and Raphaël Henry prove that smooth words coincide with the factors of infinitely derivable sequences, establish the $\Omega(n^\rho)$ lower bound over *every* binary alphabet $\{a,b\}$, and prove the matching $O(n^\rho)$ upper bound whenever $a + b$ is even (actually $a, b$ even / same parity as structured in Theorem 1.32/Corollary 1.3).
- **Still open for odd and mixed alphabets (including $\{1, 2\}$):** For the Oldenburger–Kolakoski alphabet $\{1, 2\}$ ($\rho = \log 3 / \log(3/2) \approx 2.7095$) and general odd/mixed alphabets $\{a, b\}$, Cassaigne and Henry improve the upper bound polynomial exponent, while explicitly noting (Remark 1.2) that the matching $O(n^\rho)$ upper bound remains open.
- **Boundary-cut subtlety (§1.2.5):** Replacing $\operatorname{cut}(p)$ by Huang's variant strictly enlarges the language (e.g., admitting $4^4 1^4 4^4 1^4 4^3$ over $\{1, 4\}$) and changes its complexity exponent away from $\rho$.

From the abstract of arXiv:2603.10733: "In this paper we prove that the smooth words are exactly the factors of smooth sequences and we make progress towards the conjecture that the complexity of smooth words over $\{a,b\}$ grows like $\Theta\left(n^{\log(a+b)/\log((a+b)/2)}\right)$: we prove the lower bound over any alphabet and the upper bound over even alphabets, and we improve the known upper bound over odd and mixed alphabets."

## Lean statement

Formalized in [SE967.lean](../../Boundless/Problems/Curated/SE967.lean) via:

- Exact Definition 1.7 [`cutRun`](../../Boundless/Problems/Curated/SE967.lean#L63-L64) and [`finiteDeriv`](../../Boundless/Problems/Curated/SE967.lean#L67-L73) defining smooth words [`IsSmoothWord`](../../Boundless/Problems/Curated/SE967.lean#L81-L82) and complexity [`smoothWordCount`](../../Boundless/Problems/Curated/SE967.lean#L85-L87);
- Exact Mathlib exponent [`rho`](../../Boundless/Problems/Curated/SE967.lean#L90-L91) and target conjecture [`SmoothWordComplexityConjecture`](../../Boundless/Problems/Curated/SE967.lean#L95-L101) (`Θ(n^ρ)`);
- Sanity theorem [`example1_6_not_smooth`](../../Boundless/Problems/Curated/SE967.lean#L105-L115) refuting `4^4 1^4 4^4 1^4 4^3` over `{1, 4}`.

## Sources

- Julien Cassaigne and Raphaël Henry, *The complexity of smooth words over binary alphabets*, [arXiv:2603.10733](https://arxiv.org/abs/2603.10733) (v6, November 2026, Abstract & Section 1.2).
