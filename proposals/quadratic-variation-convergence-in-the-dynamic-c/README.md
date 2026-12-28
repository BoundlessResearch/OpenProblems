# Quadratic-Variation Convergence in the Dynamic Central Limit Theorem for Mean-Field Quantum Filtering

## Question

Consider $N$ mean-field coupled finite-dimensional quantum particles on $\mathbb{C}^d$ ($2 \le d < \infty$ fixed) evolving under continuous diffusive (homodyne) quantum filtering with system operators $(H, L, A)$ as in Open Problem 3 of Kolokoltsov (`arXiv:2607.08507v2`), started from a pure product state $\gamma_0^{\otimes N}$, where $\Gamma^{(1)}_t$ is the tagged conditional state, $\gamma_t$ is the one-particle filter driven by its own innovation $B_1$ at the deterministic Hartree–Lindblad mean $\eta_t$, and $F^N_t = \sqrt{N}(\Gamma^{(1)}_t - \gamma_t)$ and $\hat{G}^N_t = \sqrt{N}(\overline{\Gamma}_t - \eta_t)$ denote the tagged fluctuation and empirical-field fluctuation. Let $M^N$ be the $\mathbb{R}^{2d^2}$-valued prelimit driving martingale pair (idiosyncratic and mean-field components viewed via basis traces $\operatorname{Tr}(E_i \cdot)$), and let $\mathrm{Sym}$ denote the space of real symmetric $2d^2 \times 2d^2$ matrices. Does Conjecture `conj:brackets` of Kar (`arXiv:2609.13346v2`, Section 7.1) hold for general non-commuting $(H, L, A)$—namely, does there exist a Borel map $\mathsf{C} : C([0,T];\mathbb{R}) \to C([0,T];\mathrm{Sym})$, adapted in the sense that $\mathsf{C}_t(w)$ depends on $w$ only through its restriction to $[0,t]$, such that for every $t \le T$,
$$\langle M^N \rangle_t - \mathsf{C}_t(B_1) \longrightarrow 0 \qquad \text{in probability as } N \to \infty,$$
completing the full dynamic central limit theorem for $(F^N, \hat{G}^N)$?

## Known

- In *A Dynamic Central Limit Theorem for Mean-Field Quantum Filtering* (`arXiv:2609.13346v2`, published September 11, 2026 and revised December 5, 2026), Sangsidhya Kar studies Open Problem 3 of Kolokoltsov's survey (`arXiv:2607.08507v2`):
  - The fluctuation pair $(F^N, \hat{G}^N)$ is tight, and every subsequential weak limit solves a closed linear system driven by $B_1$ and a square-integrable martingale limit orthogonal to $B_1$, where $\hat{G}^N$ solves an autonomous linear Gaussian equation in the limit and $F^N$ is non-autonomous.
  - In the commuting case where $H$, $L$, and $A$ are simultaneously diagonal in a common orthonormal basis (`thm:commuting`), Kar proves Conjecture `conj:brackets` and establishes the full dynamic central limit theorem with explicit limiting covariance. Moreover, an explicit example (`prop:nongauss`) demonstrates that $\mathsf{C}_t(B_1)$ need not be deterministic, so the limit of $F^N$ is Gaussian only conditionally on $B_1$ (the limiting innovation $W$), not unconditionally.
  - Outside the commuting class, Conjecture `conj:brackets` remains open (`rem:commuting-scope`: "Conjecture `conj:brackets` remains open outside the commuting class").
- Note on revision history: `arXiv:2609.13346v1` (September 2026) originally framed the remaining gap around conditional decorrelation above leading order; the December 5, 2026 revision (`v2`) replaced this with the sharp quadratic-variation convergence statement `conj:brackets`. arXiv and web searches in December 2026 found no resolution for general non-commuting $(H, L, A)$.

## Sources

- Sangsidhya Kar (2026), *A Dynamic Central Limit Theorem for Mean-Field Quantum Filtering* ([arXiv:2609.13346v2](https://arxiv.org/abs/2609.13346)), Abstract, Section 7.1 (Conjecture `conj:brackets`), and Section 7.3 (`rem:commuting-scope`).
- Vassili N. Kolokoltsov (2026), *Quantum filtering and propagation of chaos for open quantum systems, with applications to quantum feedback control and quantum mean-field games* ([arXiv:2607.08507v2](https://arxiv.org/abs/2607.08507)), Open Problem 3.
