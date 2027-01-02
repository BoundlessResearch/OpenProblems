# Competitive Ratio of Online Hybrid LLM Prefix Caching Under General Non-Monotone Rewinds

## Question

Remove the monotone-rewind ("agentic") restriction and consider **general rewind workloads** in the exact single-tier hybrid LLM caching model of `arXiv:2612.17776v1` Appendix B, where requests on disjoint contexts may perform arbitrary sequences of continuations and rewinds $x \in \{1, \dots, L - 1\}$ (including descending chains of shallow rewinds $L > x_{1} > x_{2} > \dots$). For fixed resource augmentation $\varepsilon > 0$ with $k = \lceil (1 + \varepsilon) h \rceil$ and $h \ge L_{\max} + S$ (or with $k - h = \Omega(S \cdot m \log L_{\max})$ where $m$ bounds the number of simultaneously cached contexts):
1. Does there exist a deterministic (or randomized) online eviction algorithm achieving a competitive ratio $O_{\varepsilon}(1)$ (or $O(k / (k - h + 1))$) independent of the maximum context length $L_{\max}$ and state size $S$?
2. Or does every deterministic online algorithm with $k = (1 + \varepsilon) h$ incur a competitive ratio growing unboundedly with $L_{\max}$ (e.g., $\Omega(\log L_{\max})$ or $\Omega(L_{\max}^{c})$) on general non-monotone rewind sequences?

## Known

In `arXiv:2612.17776v1` (Section 3 and Appendix B), Pan et al. formalize single-tier prefix caching for hybrid attention-plus-linear-attention LLMs as follows. A KV block occupies $1$ unit of cache memory, a recurrent state checkpoint $\sigma_{p}$ at block position $p \ge 1$ occupies $S \ge 1$ units of memory, and recomputing one block costs $1$ unit. A restore point at position $p$ of a context is the set $\pi^{p} = \{\sigma_{p}, k_{1}, \dots, k_{p}\}$ occupying $p + S$ blocks. Requests act on mutually disjoint contexts: a request on a context of current length $L$ either starts it with $l \ge 1$ blocks (when $L = 0$), continues it at $x = L$ with $l \ge 0$ new blocks, or **rewinds** it to a target position $x \in \{1, \dots, L - 1\}$ and appends $l \ge 0$ new blocks, leaving the context at length $L' = x + l \ge 1$. To serve the request, an algorithm resumes from any currently cached usable restore point $\pi^{c}$ with $c \le x$ (or from scratch with $c = 0$), pays recomputation cost $L' - c$, computes the blocks and states on $(c, L']$, and keeps $\pi^{L'}$ in its cache afterward (with $L' + S \le h$ always guaranteed). An online algorithm has cache capacity $k$ and is compared against an offline optimum $\mathrm{OPT}$ with cache capacity $h \le k$; it is $\rho$-competitive if $\mathrm{ALG} \le \rho \cdot \mathrm{OPT} + \beta$ for a constant $\beta$ independent of the request sequence.

While pure KV caching has an exact polynomial-time offline optimum and an optimal $k/(k-h+1)$-competitive deterministic online algorithm via LRU (Proposition 1), hybrid caching is strongly NP-hard offline for every fixed $S \ge 1$ (Theorem 4). For the online problem, **Theorem 3** (Section 3.2 and Appendix B) proves that a Landlord-plus-protected-cover algorithm achieves competitive ratio within $9/8$ of the deterministic lower bound $K/(K - H + 1)$ (where $K = \lfloor k/(S+1) \rfloor$ and $H = \lfloor h/(S+1) \rfloor$), **provided two structural assumptions hold**:
1. **Agentic (monotone-rewind) workload restriction**: every rewind that is not deep ($x > r(L - x)$ where $r = (h - S - 1)/(k - \Lambda - h + 1)$) must land at or above the previous rewind target $x_{i}$ of the same context;
2. **Logarithmic protected-state resource augmentation**: $k - h \ge 9\Lambda + 16S$ where $\Lambda \ge 2S \sum_{j} \lceil \log_{1+r}(L_{j}/(1+r)) \rceil^{+}$ across active contexts.

The proof of Proposition 5 relies critically on the monotone-rewind restriction: after a rewind to $x$, the greedy cover $P_{i}$ is rebuilt only on $[x, L']$ from states freshly computed after $c \le x$, while any earlier checkpoints below $x$ may be too sparse for a subsequent non-monotone shallow rewind $x' < x$ whose window $[x' - r(x - x'), x']$ shrinks as the context length shortens.

## Sources

- [Premix: Towards Optimal Caching for Hybrid LLM Serving (arXiv:2612.17776)](https://arxiv.org/abs/2612.17776)
