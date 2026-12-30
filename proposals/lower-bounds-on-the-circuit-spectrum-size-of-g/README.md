# Lower Bounds on the Circuit Spectrum Size of General Simple Connected Binary Matroids

## Question

For a matroid $M$, the **circuit spectrum** of $M$ is the set $\{|C| : C \in \mathcal{C}(M)\}$ of cardinalities of its circuits, and for an element $e \in E(M)$, the **circuit $e$-spectrum** is the set $\{|C| : e \in C \in \mathcal{C}(M)\}$ of sizes of circuits containing $e$. A matroid $M$ is **binary** if it is representable over $\mathbb{F}_2$, **simple** if it has no loops or $2$-element circuits, and **connected** if every two distinct elements of $E(M)$ lie in a common circuit; its **cogirth** (minimum cocircuit size) is $d = \min\{|C^*| : C^* \in \mathcal{C}(M^*)\}$.

**Question (`arXiv:2611.23730v2`, Section 1):** Let $M$ be a simple connected binary matroid with minimum cocircuit size $d \ge 3$. Find a function $f(d)$ such that the size of the circuit spectrum of $M$ is at least $f(d)$—in particular, determine the best-possible lower bound function $f(d)$ for general binary matroids without minor-exclusion hypotheses.

In `arXiv:2611.23730v2` (Abstract, `Circuit_spectra_for_binary_matroids.tex` L71), Bing Wei, Haidong Wu, and Shunzhe Zhang state: *"For general binary matroids, it is still an open question to find a lower bound for the size of the circuit spectra."* Immediately following: *"In this paper, we give best-possible such lower bounds for connected binary matroids that do not contain both the Fano matroid and its dual as minors."*

## Known

- **Graph-theoretic motivation (Erdős 1992; Sudakov–Verstraëte 2008)**: Erdős (1992) conjectured that every connected graph $G$ with girth $g$ and average degree $d$ has a cycle spectrum of size $\Omega(d^{\lfloor (g-1)/2 \rfloor})$, which Sudakov and Verstraëte (2008) proved in a stronger form (identifying cycles forming consecutive-length arithmetic progressions). In a companion graph-dual result, Wei, Wu, and Zhang resolved Erdős's dual question for bond spectra of graphs of girth at least $7$.
- **Small circuit spectra in binary matroids (Murty 1971; Lemos–Reid–Wu 2011)**: Murty (*Equicardinal matroids*, *J. Combin. Theory Ser. B* 11:120–126, 1971) characterized all connected binary matroids whose circuit spectrum has size $1$ (in particular, simple connected equicardinal binary matroids have minimum cocircuit size at most $4$, so $|C(M)| \ge 2$ whenever $d \ge 5$). Lemos, Reid, and Wu (*On the circuit-spectrum of binary matroids*, *European J. Combin.* 32(6):861–869, 2011) characterized all connected binary matroids with circuit spectrum size $2$ whose largest circuit size is odd, while the case of spectrum size $2$ with even maximum circuit size (as well as general larger spectra) remains open.
- **Sharp bounds excluding $\{F_7, F_7^*\}$ as minors (Wei–Wu–Zhang 2026)**: For any simple connected binary matroid $M$ with minimum cocircuit size $d \ge 3$ that does not contain both the Fano matroid $F_7$ and its dual $F_7^*$ as minors, Wei, Wu, and Zhang (`arXiv:2611.23730v2`, November 2026) prove:
  1. For every element $e \in E(M)$, the circuit $e$-spectrum of $M$ has size at least $d - 2$ (best possible).
  2. The circuit spectrum of $M$ has size at least $d - 1$, except when $M \cong F_7, F_7^*, R_{10}$, in which cases the circuit spectrum has size $d - 2$.
- **Sublinear upper barrier from affine geometries**: Over general binary matroids (including those containing both $F_7$ and $F_7^*$ minors), a linear lower bound in $d$ is impossible: Wei, Wu, and Zhang (`Circuit_spectra_for_binary_matroids.tex` L206) note that the binary affine geometry $AG(2k+1, 2)$ is simple and connected with minimum cocircuit size $d = 4^k$ while possessing only $k$ circuit sizes $\{4, 6, \dots, 2k+2\}$, capping any universal lower bound $f(d)$ at $O(\log d)$ (at most $\frac{1}{2}\log_2 d$). Furthermore, replacing minimum cocircuit size $d$ by matroid rank $r(M)$ fails completely: taking the parallel connection $P_k(F_7^*, e)$ of $k$ copies of $F_7^*$ at an element $e$ yields a simple connected binary matroid of arbitrarily large rank $3k+1$ with $d = 3$ and constant circuit spectrum $\{4, 6\}$ of size $2$.

In the primary source ([arXiv:2611.23730](https://arxiv.org/abs/2611.23730)), the authors state verbatim: "For general binary matroids, it is still an open question to find a lower bound for the size of the circuit spectra."

## Sources

- Bing Wei, Haidong Wu, and Shunzhe Zhang (November 2026), *Circuit spectra for binary matroids* ([arXiv:2611.23730v2](https://arxiv.org/abs/2611.23730)), Abstract and Section 1.
- Manoel Lemos, Talmage James Reid, and Haidong Wu (2011), *On the circuit-spectrum of binary matroids*, European Journal of Combinatorics 32(6):861–869 ([DBLP record](https://dblp.org/rec/journals/ejc/LemosRW11)).
- U. S. R. Murty (1971), *Equicardinal matroids*, Journal of Combinatorial Theory, Series B 11:120–126.
- Bing Wei, Haidong Wu, and Shunzhe Zhang, *On the dual of Erdős' circuit spectrum problem* ([FAU Combinatorics abstract](https://www.math.fau.edu/combinatorics/abstracts/zhang-shunzhe-57.pdf)).
