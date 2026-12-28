# Avoiding Exponential Dependence on k in the Polynomial Degree for Robust l0-Low Rank Approximation

## Question

In **Robust $\ell_0$-Low Rank Approximation** over a finite alphabet $\Sigma$ of size $p$ (or over a finite field $\mathbb{F}_p$), given an $m \times n$ matrix $A$, a target rank $k$, and an error budget $B$, the goal is to decide whether $A$ can be approximated within Hamming distance at most $B$ by a matrix of rank at most $k$ (or equivalently, in the categorical clustering formulation via reduction to Constrained Clustering with Outliers).

Can the exponential dependence on $k$ in the degree of the polynomial $(mn)^{f(k)}$ of the known XP running time for Robust $\ell_0$-Low Rank Approximation be avoided—even when $p$ is a constant? Specifically, is there an algorithm whose running time has exponent $f(k)$ that is polynomial (or even linear) in $k$?

## Known

- Bandyapadhyay, Fomin, Golovach, and Simonov (MFCS 2021) gave an XP algorithm for Robust $\ell_0$-Low Rank Approximation via a reduction to Constrained Clustering with Outliers, where the exponent of $(mn)$ depends exponentially on $k$ (e.g., $p^{O(k)}$).
- The problem is $\mathrm{W}[1]$-hard parameterized by $k$ (even for constant $p=2$ and $B=0$), so an FPT algorithm with running time $f(k) \cdot (mn)^{O(1)}$ is ruled out under $\mathrm{W}[1] \neq \mathrm{FPT}$.
- In the conclusion (pp. 14:12–14:13), the authors state: *"The most interesting open question, by our opinion, is whether the exponential dependence on $k$ in the degree of the polynomial of the input size in the running time produced by our reduction of Robust $\ell_0$-Low Rank Approximation to Constrained Clustering with Outliers could be avoided, even if $p$ is a constant. Can the dependence of $k$ be made polynomial (or even linear)?"*

## Sources

- Sayan Bandyapadhyay, Fedor V. Fomin, Petr A. Golovach, and Kirill Simonov, *Parameterized Complexity of Feature Selection for Categorical Data Clustering*, MFCS 2021, LIPIcs Vol. 202, Article 14, pp. 14:1–14:15 ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol202-mfcs2021/LIPIcs.MFCS.2021.14/LIPIcs.MFCS.2021.14.pdf)).
