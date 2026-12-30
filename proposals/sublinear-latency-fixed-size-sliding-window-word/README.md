# Sublinear-Latency Fixed-Size Sliding Window Word-RAM Algorithms for All Deterministic Context-Free Languages

## Question

Does every deterministic context-free language ($\mathrm{DCFL}$) admit a one-way fixed-size sliding window algorithm ($\mathbf{1F}$) on a unit-cost Word-RAM with logarithmic word size $\mathcal{O}(\log n)$ and worst-case latency $\mathcal{O}(n^{1 - \epsilon})$ per update or query operation for some constant $\epsilon > 0$, where $n$ is the window length?

## Known

- In the unit-cost Word-RAM model with $\mathcal{O}(\log n)$-bit words and initial blank window $\square^n$, Ganardi, Jachiet, Lohrey, and Schwentick (FSTTCS 2022 / arXiv:2209.14835v1) proved worst-case constant $\mathcal{O}(1)$ latency in the most general two-way variable-size deque model ($\mathbf{2V}$) for all regular languages and all visibly pushdown languages ($\mathbf{VPL}$), and $\mathcal{O}(\log n)$ worst-case latency for all deterministic one-counter languages ($\mathbf{DOCL}$).
- On the lower-bound side, Ganardi et al. proved that there exists a fixed real-time deterministic context-free language $L$ such that, assuming the Online Matrix–Vector Multiplication ($\mathrm{OMv}$) conjecture, no $\mathbf{1F}$-algorithm with $\mathcal{O}(\log n)$-bit words can achieve latency $n^{1/2 - \epsilon}$ for any $\epsilon > 0$.
- The best known general upper bound for arbitrary $\mathrm{DCFL}$s in the $\mathbf{1F}$ sliding-window setting is $\mathcal{O}(n / \log n)$ (using word-level bit-parallel speedups over linear parsing), leaving a wide polynomial gap between $n^{1/2}$ and $n^{1-\epsilon}$.

In the primary source ([arXiv:2209.14835](https://arxiv.org/abs/2209.14835)), the authors state verbatim: "Low-latency sliding window algorithms for regular and context-free languages are studied, where latency refers to the worst-case time spent for a single window update or query."

## Sources

- Moses Ganardi, Louis Jachiet, Markus Lohrey, and Thomas Schwentick, *Low-Latency Sliding Window Algorithms for Formal Languages*, FSTTCS 2022 / arXiv:2209.14835v1 (2022), Section 5 (Open Problems): https://arxiv.org/abs/2209.14835
