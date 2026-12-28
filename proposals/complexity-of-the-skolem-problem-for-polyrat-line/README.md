# Complexity of the Skolem Problem for PolyRat Linear Recurrence Sequences

## Question

An integer linear recurrence sequence (LRS) $(u_n)_{n \ge 0}$ of order $d \ge 1$ satisfies $u_{n+d} = \sum_{j=0}^{d-1} c_j u_{n+j}$ for integer coefficients $c_0, \dots, c_{d-1}$ and initial values $u_0, \dots, u_{d-1} \in \mathbb{Z}$. The sequence belongs to the class $\mathrm{PolyRat}$ if every root of its characteristic polynomial $x^d - \sum_{j=0}^{d-1} c_j x^j$ is a root of a rational number (equivalently, its characteristic polynomial divides a finite product of binomials $b_i x^{k_i} - c_i$ with $b_i, k_i \ge 1$).

Given a $\mathrm{PolyRat}$ LRS with coefficients and initial values encoded in binary, the **Skolem problem for $\mathrm{PolyRat}$** asks whether there exists an index $n \in \mathbb{N}$ such that $u_n = 0$. What is the exact computational complexity of this problem, and in particular, does it belong to $\mathrm{NP}$?

## Known

- Barloy, Fijalkow, Lhote, and Mazowiecki (CSL 2020) introduced $\mathrm{PolyRat}$ as a robust class of LRS closed under natural operations and studied its decision problems. In Section 5 (p. 9:14) they state: *"We leave open the precise complexity of the Skolem problem for PolyRat."*
- For the subclass of LRS whose eigenvalues are roots of unity, Akshay, Balaji, and Vyas (MFCS 2017) proved that the Skolem problem is $\mathrm{NP}$-complete. Since roots of unity are roots of rational numbers, the Skolem problem for $\mathrm{PolyRat}$ is $\mathrm{NP}$-hard.
- Decidability of the Skolem problem for LRS whose characteristic roots are roots of rationals follows from earlier results (e.g., Rebiha 2014), and for *fixed* order the problem lies in $\mathrm{coRP}$ (Bacik, Ouaknine, and Worrell, 2025). However, for unbounded order, the $\mathrm{NP}$-completeness algorithm for roots-of-unity LRS does not extend to $\mathrm{PolyRat}$, leaving membership in $\mathrm{NP}$ open.

## Sources

- Corentin Barloy, Nathanaël Fijalkow, Nathan Lhote, and Filip Mazowiecki, *A Robust Class of Linear Recurrence Sequences*, CSL 2020, LIPIcs Vol. 152, Article 9, pp. 9:1–9:16 ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol152-csl2020/LIPIcs.CSL.2020.9/LIPIcs.CSL.2020.9.pdf)).
- S. Akshay, Nikhil Balaji, and Nikhil Vyas, *Complexity of Restricted Variants of Skolem and Positivity Problems*, MFCS 2017, LIPIcs Vol. 83, pp. 31:1–31:14 ([DOI](https://doi.org/10.4230/LIPIcs.MFCS.2017.31)).
