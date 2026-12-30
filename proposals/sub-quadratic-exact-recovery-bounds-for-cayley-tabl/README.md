# Sub-Quadratic Exact Recovery Bounds for Cayley-Table Completion Under Flatness Priors

## Question

Let $G$ be a finite group of order $n$ with multiplication $\circ : G \times G \to G$ and one-hot structure tensor $\delta_{abc} = \mathbf{1}_{\{a \circ b = c\}}$. Huh (`arXiv:2605.29885v1`, COLT 2026 Open Problem) considers operator-valued tensor factorizations
$$T_{abc}(\Theta) := \frac{1}{n}\operatorname{Tr}(A_a B_b C_c), \qquad A_a, B_b, C_c \in \mathbb{C}^{n \times n},$$
minimizing the parameter-sensitivity Hessian trace of the empirical reconstruction loss on an observed subset $\Omega \subseteq G \times G$ (over supported triples $(a,b,a\circ b)$ for $(a,b)\in\Omega$, $\mathcal{H}_\Omega(\Theta)$ reduces to $\sum_{(a,b)\in\Omega}(\|B_b C_{a\circ b}\|_F^2 + \|C_{a\circ b} A_a\|_F^2 + \|A_a B_b\|_F^2)$ up to normalization) among exact interpolants of $\Omega$.

Open Problem 2 (Sample Complexity of the Canonical Testbed) of Huh (`arXiv:2605.29885v1`, Section 4):
Can we formally establish an exact recovery guarantee showing that the global minimizer of the flatness-regularized empirical loss perfectly completes the group table with high probability given only $\mathcal{O}(n \log n)$ uniformly sampled entries?

## Known

- **Failure of geometric nuclear-norm priors**: Because finite-group multiplication tables are Latin cubes whose unfoldings have full rank $r = n$ with flat singular spectra, standard matrix-completion nuclear-norm penalties cannot succeed below $\Omega(n^2)$ entries (in fact failing deterministically whenever even one entry is missing under zero or uniform-simplex imputation).
- **Full-table characterization**: Huh, Horesh, and Jeong (`arXiv:2511.23152v5`, November 2026) analyzed the fully observed limit $\Omega = G \times G$, proving the universal lower bound $\mathcal{H}_{\inf}(\delta) \ge 3 n^2$, attained if and only if $\delta$ is isotopic to a finite group via its regular representation (up to $\mathrm{GL}(n,\mathbb{C})$ / unitary gauge), while explicitly stating in Section 6 that extending the theory to partial observations and proving sample complexity bounds remain open.
- **Partial 2026 sub-quadratic results ($O(n^{3/2} \log n)$)**: In an unrefereed Zenodo note (`ARXP-30061`), Wawrzyniak proved deterministic exact recovery for explicit generating-set masks of size $O(n \log n)$, established high-probability uniform random exact recovery at sample complexity $O(n^{3/2} \log n)$ under supported-triple minimization (while showing that summing the unweighted Hessian trace over all output classes $c \in G$ admits a rank-$2$ counterexample on $2n$-edge cycle masks), and showed a universal-group $\Omega(n^{4/3})$ CAT(0) obstruction, explicitly leaving the uniform-random sample-complexity gap between $\Omega(n \log n)$ and $O(n^{3/2} \log n)$ open through December 2026.

In the primary source ([arXiv:2605.29885](https://arxiv.org/abs/2605.29885)), the authors state verbatim: "We pose the open problem of establishing formal exact recovery bounds for Cayley-table completion, and challenge the community to generalize continuous flatness priors to autonomously discover broader discrete algorithmic axioms without combinatorial search."

## Sources

- Dongsung Huh, *Open Problem: Separating Geometric and Algorithmic Compression via Cayley-Table Completion*, COLT 2026 Open Problem, [`arXiv:2605.29885v1`](https://arxiv.org/abs/2605.29885) (May 2026; Sections 3–4, Open Problem 2).
- Dongsung Huh, Lior Horesh, and Halyun Jeong, *Functional Compression as Occam's Razor: Algebraic Complexity from Sensitivity Minimization*, [`arXiv:2511.23152v5`](https://arxiv.org/abs/2511.23152) (November 2026).
- Caribbean Z. Wawrzyniak, *Partial Results Toward ARXP-30061: Strict Separation of Flatness-Based Algorithmic Compression and Geometric Matrix Completion on Finite-Group Cayley Tables*, [Zenodo 24785664](https://zenodo.org/records/24785664/files/ARXP-30061_Cayley_Table_Completion_Separation.pdf) (2026).
