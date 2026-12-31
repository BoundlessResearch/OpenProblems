# Cell-Probe Lower Bound of Ω((log n / log log n)^2) for Dynamic 2D Range Parity

## Question

Consider the dynamic 2D range parity problem on an $n \times n$ grid over $\mathbb{F}_2$ in Yao's cell-probe model with polynomial space $S \le n^c$ and word size $w = \Theta(\log n)$ bits:
- `update(x, y)`: flips the bit at grid coordinate $(x, y) \in [n] \times [n]$;
- `query(x, y)`: returns the $\mathbb{F}_2$ parity $\bigoplus_{x' \le x,\, y' \le y} A[x', y']$ of the prefix rectangle $[0, x] \times [0, y]$.

**Open Problem (`arXiv:2603.25914v2`, Section 1; Viola Open Question 15.24):** Prove an $\Omega\bigl((\log n / \log\log n)^2\bigr)$ cell-probe lower bound for dynamic 2D range parity.

## Known

From the source abstract (arXiv:2603.25914):

> "We resolve the long-standing open problem of Boolean dynamic data structure hardness, proving an unconditional lower bound of $\Omega((\log n/\log\log n)^2)$ for the Multiphase Problem of Patrascu [STOC 2010] (instantiated with Inner Product over $\mathbb{F}_2$)."


- Pătraşcu (STOC 2007) proved an $\Omega\bigl((\log n / \log\log n)^2\bigr)$ cell-probe lower bound for dynamic 2D range *counting* (over larger integer sums) with $w = \Theta(\log n)$, whereas for Boolean range *parity* Larsen (FOCS 2012) / Pătraşcu-style arguments only yielded $\widetilde{\Omega}(\log^{1.5} n)$.
- Ko (`arXiv:2603.25914v2`, FOCS 2026 to appear) broke the $(\log n)^{1.5}$ barrier for dynamic Boolean data structures by proving an $\Omega\bigl((\log n / \log\log n)^2\bigr)$ worst-case lower bound for the $\mathbb{F}_2$ Inner-Product / Multiphase Problem, and subsequently (`arXiv:2611.11508v1`, Nov 2026) established tight amortized bounds for Multiphase Disjointness, reachability, subgraph connectivity, and triangle detection.
- Because Ko's lower bounds rely on the Multiphase Problem rather than range parity directly, achieving $\Omega\bigl((\log n / \log\log n)^2\bigr)$ for dynamic 2D range parity (Viola, *Mathematics of Computation*, Open Question 15.24) remains open.

## Sources

- Young Kun Ko, "An $\Omega((\log n/\log\log n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", [arXiv:2603.25914v2](https://arxiv.org/abs/2603.25914), Sep 2026 (FOCS 2026 to appear), Section 1.
- Young Kun Ko, "Tight Amortized Cell-Probe Lower Bounds for Dynamic Boolean Data Structures", [arXiv:2611.11508v1](https://arxiv.org/abs/2611.11508), Nov 2026.
- Emanuele Viola, *Mathematics of Computation* (2026), Open Question 15.24 (as cited in `arXiv:2603.25914v2`).
