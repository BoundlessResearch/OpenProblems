# Impossibility of O(1) Dynamic Prefix Maintenance for the Multiplicative Monoid U_1 = {0, 1}

## Question

In the dynamic prefix problem for the two-element multiplicative monoid $U_1 = (\{0, 1\}, \times)$ (equivalently, dynamic prefix-AND / predecessor search on a bit array), we are given an initial word $w \in \{0, 1\}^n$ to preprocess in $O(n)$ time on the unit-cost Word-RAM model with word length $W = \Theta(\log n)$ bits, and must support single-position letter substitutions $w[i] \leftarrow b$ and prefix product queries $\prod_{j=0}^{i} w[j]$ (equivalently, whether the prefix $w[0..i]$ contains a $0$).

Is it impossible to maintain the dynamic prefix problem for $U_1$ in $O(1)$ worst-case time per update and query on the unit-cost Word-RAM model with $O(n)$ preprocessing?

> "We show that languages not in $\mathbf{Q}\mathbf{SG}$ admit a reduction from the prefix problem for a cyclic group, so that they require $\Omega(\log |w| / \log \log |w|)$ operations in the worst case; and that $\mathbf{Q}\mathbf{SG}$ languages not in $\mathbf{Q}\mathbf{L}\mathbf{ZG}$ admit a reduction from the prefix problem for the multiplicative monoid $U_1 = \{0, 1\}$, which we conjecture cannot be maintained in $O(1)$. This yields a conditional trichotomy."
> — Antoine Amarilli, Louis Jachiet, and Charles Paperman, *Dynamic Membership for Regular Languages* (`arXiv:2102.07728v2`, Abstract & Section 2 Conjecture 2.3).

The formalization in [SE971.lean](../../Boundless/Problems/Curated/SE971.lean) defines the prefix product [`prefixProdU1`](../../Boundless/Problems/Curated/SE971.lean#L38), bit update [`updateBit`](../../Boundless/Problems/Curated/SE971.lean#L42), a full unit-cost Word-RAM execution model [`stepWordRAM`](../../Boundless/Problems/Curated/SE971.lean#L80) and [`runWordRAM`](../../Boundless/Problems/Curated/SE971.lean#L125) (including `mul`, `div`, `mod`, `jlt`, bitwise operations, shifts, and random-access memory), dynamic correctness [`DynamicU1WordRAM.IsCorrectWithin`](../../Boundless/Problems/Curated/SE971.lean#L144), and Conjecture 2.3 [`DynamicU1PrefixNotO1`](../../Boundless/Problems/Curated/SE971.lean#L182), with sanity check [`sanity_prefix_update`](../../Boundless/Problems/Curated/SE971.lean#L188).

## Known

From the source abstract (arXiv:2102.07728):

> "We study the dynamic membership problem for regular languages: fix a language L, read a word w, build in time O(|w|) a data structure indicating if w is in L, and maintain this structure efficiently under letter substitutions on w."


- Amarilli, Jachiet, and Paperman (ICALP 2021, `arXiv:2102.07728v2`) classify dynamic membership for regular word languages under single-letter substitutions: languages in $\mathbf{Q}\mathbf{L}\mathbf{ZG}$ admit $O(1)$ maintenance, languages in $\mathbf{Q}\mathbf{SG}$ admit $O(\log\log n)$ maintenance (via dynamic predecessor / van Emde Boas–type data structures), and languages outside $\mathbf{Q}\mathbf{SG}$ require $\Omega(\log n / \log\log n)$ time unconditionally (via Fredman–Saks lower bounds for cyclic group prefix sums).
- For $\mathbf{Q}\mathbf{SG} \setminus \mathbf{Q}\mathbf{L}\mathbf{ZG}$, dynamic membership reduces from prefix-$U_1$; proving Conjecture 2.3 establishes a clean $O(1)$ vs. super-constant separation and completes the dynamic trichotomy. Follow-up work on dynamic membership for regular tree languages (Amarilli, Barloy, Jachiet, and Paperman, `arXiv:2504.17536v2`, Jul 2025) continues to rely on the non-$O(1)$ hypothesis for prefix-$U_1$ as open.

## Sources

- Antoine Amarilli, Louis Jachiet, and Charles Paperman, *Dynamic Membership for Regular Languages*, ICALP 2021 / `arXiv:2102.07728v2` [cs.FL], 04 Jun 2021, https://arxiv.org/abs/2102.07728.
- Antoine Amarilli, Corentin Barloy, Louis Jachiet, and Charles Paperman, *Dynamic Membership for Regular Tree Languages*, `arXiv:2504.17536v2` [cs.FL], 02 Jul 2025, https://arxiv.org/abs/2504.17536.
