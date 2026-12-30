# Avoiding Exponential Dependence on k in the Polynomial Degree for Robust l0-Low Rank Approximation

## Question

In **Robust $\ell_0$-Low Rank Approximation** over a finite field $\mathbb{F}_p$ (of prime order $p$), given an $m \times n$ matrix $A \in \mathbb{F}_p^{m \times n}$, a target rank $k \in \mathbb{N}$, an outlier budget $\ell \in \mathbb{N}$ (maximum number of removable columns), and an entrywise error budget $B \in \mathbb{N}$, the goal is to decide whether there exists a set of at most $\ell$ outlier columns whose deletion yields a submatrix $A'$ that can be approximated within Hamming distance ($\ell_0$-norm) at most $B$ by a matrix of $\mathbb{F}_p$-rank at most $k$.

For constant $p$ (and parameterized by $B$ and $k$, or with $B$ fixed/parameterized as in the FPT-in-$B$ regime), can the exponential dependence on $k$ in the degree of the polynomial $(mn)^{f(k)}$ of the known XP running time for **Robust $\ell_0$-Low Rank Approximation** be avoided? Specifically, is there an algorithm whose running time has the form $g(p, k, B) \cdot (mn)^{f(k)}$ where the polynomial exponent $f(k)$ is polynomial (or even linear) in $k$ rather than $O(p^k)$?

## Known

- Bandyapadhyay, Fomin, Golovach, and Simonov (MFCS 2021; journal version *ACM Trans. Comput. Theory* 15(3–4), Article 7, 2023, DOI `10.1145/3604797`, `arXiv:2105.03753v2`) reduce **Robust $\ell_0$-Low Rank Approximation** over $\mathbb{F}_p$ to **Constrained Clustering with Outliers** with $k' = p^k$ clusters over alphabet $\Sigma = \mathbb{F}_p$.
- By Theorem 2.4 of the journal version (`arXiv:2105.03753v2`), Constrained Clustering with Outliers is solvable in time $(k' B)^{\mathcal{O}(k' B)} |\Sigma|^{k' B} \cdot n^{\mathcal{O}(k')} \cdot m^2$, which for $k' = p^k$ yields an algorithm for Robust $\ell_0$-Low Rank Approximation with input-size exponent $\mathcal{O}(p^k)$—that is, FPT in $B$ when $p$ and $k$ are constants (Theorem 2.6), and XP in $k$ when $p$ and $B$ are bounded, but with a singly exponential dependence $p^k$ in the exponent of $n$.
- With the outlier budget $\ell$ present, the problem is $\mathrm{W}[1]$-hard parameterized by $k$ even for $p = 2$ and $B = 0$ (whereas without outliers, $\ell = 0, B = 0$ is just testing $\operatorname{rank}_{\mathbb{F}_2}(A) \le k$ in polynomial time), ruling out an FPT algorithm of the form $f(k) \cdot (mn)^{\mathcal{O}(1)}$ under $\mathrm{W}[1] \neq \mathrm{FPT}$.
- In the conclusion (MFCS 2021 pp. 14:12–14:13; `arXiv:2105.03753v2`), the authors state: *"The most interesting open question, by our opinion, is whether the exponential dependence on $k$ in the degree of the polynomial of the input size in the running time produced by our reduction of Robust $\ell_0$-Low Rank Approximation to Constrained Clustering with Outliers could be avoided, even if $p$ is a constant. Can the dependence of $k$ be made polynomial (or even linear)?"*
- Literature checks through December 2026 found no subsequent algorithm eliminating the $O(p^k)$ exponent in $n$ for Robust $\ell_0$-Low Rank Approximation over $\mathbb{F}_p$.

## Sources

- Sayan Bandyapadhyay, Fedor V. Fomin, Petr A. Golovach, and Kirill Simonov, *Parameterized Complexity of Feature Selection for Categorical Data Clustering*, MFCS 2021, LIPIcs Vol. 202, Article 14, pp. 14:1–14:15 ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol202-mfcs2021/LIPIcs.MFCS.2021.14/LIPIcs.MFCS.2021.14.pdf)).
- Sayan Bandyapadhyay, Fedor V. Fomin, Petr A. Golovach, and Kirill Simonov, *Parameterized Complexity of Feature Selection for Categorical Data Clustering*, *ACM Transactions on Computation Theory* 15(3–4), Article 7 (2023), DOI [`10.1145/3604797`](https://doi.org/10.1145/3604797), [`arXiv:2105.03753v2`](https://arxiv.org/abs/2105.03753).
