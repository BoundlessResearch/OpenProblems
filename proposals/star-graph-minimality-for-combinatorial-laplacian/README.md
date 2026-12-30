# Star Graph Minimality for Combinatorial Laplacian Von Neumann Entropy

## Question

Let $G = (V, E)$ be a connected simple graph on $n \ge 2$ vertices with combinatorial Laplacian $L(G) = D(G) - A(G)$, where $D(G)$ is the diagonal matrix of vertex degrees and $A(G)$ is the adjacency matrix of $G$. Normalizing by its trace gives the positive semidefinite unit-trace density matrix
$$\rho(G) = \frac{1}{\operatorname{tr} L(G)} L(G).$$
If $\{\lambda_1, \dots, \lambda_n\}$ are the eigenvalues of $\rho(G)$ (counted with multiplicity), the *von Neumann entropy* of $G$ is
$$S(G) = -\sum_{i=1}^{n} \lambda_i \log_2 \lambda_i,$$
with $0 \log_2 0 := 0$.

Does **Conjecture 1.2** of Michael Dairyko, Leslie Hogben, Jephian C.-H. Lin, Joshua Lockhart, David Roberson, Simone Severini, and Michael Young (`arXiv:1609.00420v1`, Section 1) hold: for every integer $n \ge 2$ and every connected graph $G$ on $n$ vertices, is
$$S(K_{1, n-1}) \le S(G),$$
where $K_{1,n-1}$ is the star graph on $n$ vertices?

## Known

- Posed originally as an open question by Passerini and Severini (2009) and formally conjectured in Dairyko et al. (*Linear Algebra Appl.* 521 (2017), 240–253 / `arXiv:1609.00420v1`, Conjecture 1.2). Over *all* graphs on $n$ vertices (including disconnected graphs), the global minimum $S(G) = 0$ is attained precisely by $K_2 \mathbin{\dot{\cup}} \overline{K_{n-2}}$ and the global maximum $\log_2(n-1)$ by $K_n$.
- **Exact star value and computational verification (`arXiv:1609.00420v1`):** The star has $S(K_{1,n-1}) = \log_2(2n-2) - \frac{n}{2n-2}\log_2 n$. Sage computations verify $S(K_{1,n-1}) \le S(G)$ for all connected graphs up to $n \le 8$ vertices and for all trees up to $n \le 15$ vertices.
- **Asymptotic and Rényi $2$-entropy bounds:** Dairyko et al. prove (Theorem 3.8) that $K_{1,n-1}$ minimizes the Rényi $2$-entropy $H_2(G)$ over all connected graphs of order $n$, and deduce (Theorem 2.3) that asymptotically almost all graphs of order $n$ satisfy $S(G) \ge S(K_{1,n-1})$.
- **Edge additions and normalized Laplacians:** Adding an edge to $K_{1,n-1}$ strictly increases the von Neumann entropy (Li–Chen–Yang, `arXiv:1507.05491v2`), even though in general adding an edge to a connected graph can decrease $S(G)$ (Dairyko et al., Proposition 4.1). Note also that if one replaces the combinatorial Laplacian $L(G)$ by the symmetric normalized Laplacian, the star asymptotically *maximizes* entropy instead (Simmons–Coon–Datta, `arXiv:1703.01142v2`).

From the abstract of arXiv:1609.00420: "We conjecture that all connected graphs of order $n$ have von Neumann entropy at least as great as the star $K_{1,n-1}$ and prove this for almost all graphs of order $n$."

## Lean statement

Formalized in [FM576.lean](../../Boundless/Problems/Curated/FM576.lean) via:

- [`densityMatrix`](../../Boundless/Problems/Curated/FM576.lean#L42-L45) defining $\rho(G) = (\operatorname{tr} L(G))^{-1} \cdot L(G)$ over `SimpleGraph.lapMatrix ℝ`, and [`isHermitian_densityMatrix`](../../Boundless/Problems/Curated/FM576.lean#L48-L52) proving Hermitian symmetry;
- [`vonNeumannEntropy`](../../Boundless/Problems/Curated/FM576.lean#L56-L57) defining $S(G) = \sum_i \operatorname{negMulLog}(\lambda_i) / \log 2$ using Mathlib's `Matrix.IsHermitian.eigenvalues` and `Real.negMulLog`;
- [`starGraphFin`](../../Boundless/Problems/Curated/FM576.lean#L60-L61) constructing $K_{1,n-1}$ via `SimpleGraph.starGraph`;
- [`StarMinimizesVonNeumannEntropy`](../../Boundless/Problems/Curated/FM576.lean#L68-L70) formalizing Conjecture 1.2.
- Sanity theorems verify [`isHermitian_densityMatrix`](../../Boundless/Problems/Curated/FM576.lean#L48-L52), [`starGraphFin_connected`](../../Boundless/Problems/Curated/FM576.lean#L75-L77), [`starGraphFin_deg_center`](../../Boundless/Problems/Curated/FM576.lean#L80-L82), and [`starGraphFin_deg_leaf`](../../Boundless/Problems/Curated/FM576.lean#L85-L87).

## Sources

- Michael Dairyko, Leslie Hogben, Jephian C.-H. Lin, Joshua Lockhart, David Roberson, Simone Severini, and Michael Young, *Note on von Neumann and Rényi entropies of a Graph*, Linear Algebra Appl. 521 (2017), 240–253 / [arXiv:1609.00420](https://arxiv.org/abs/1609.00420) (v1, September 2016, Abstract & Conjecture 1.2).
- Jian-Qiang Li, Xiu-Bo Chen, and Yi-Xian Yang, *Quantum state representation based on combinatorial Laplacian matrix of star-relevant graph*, [arXiv:1507.05491](https://arxiv.org/abs/1507.05491) (v2, September 2015).
- David E. Simmons, Justin P. Coon, and Animesh Datta, *Symmetric Laplacians, Quantum Density Matrices and their Von-Neumann Entropy*, [arXiv:1703.01142](https://arxiv.org/abs/1703.01142) (v2, March 2017).
