# Is there a truly subquadratic algorithm for General Position Testing (detecting three collinear points)?

## Question

Given $n$ distinct points with integer coordinates in the plane, General Position Testing asks whether some three of them are collinear. On the word-RAM with $w=O(\log n)$-bit words, is there an algorithm running in truly subquadratic time $O(n^{2-\varepsilon})$ for some constant $\varepsilon>0$ that decides General Position Testing?

## Known

Via point-line duality and arrangement construction, General Position Testing is solvable in $O(n^2)$ time (Chazelle–Guibas–Lee 1985; Edelsbrunner–O'Rourke–Seidel 1986). Gajentaan and Overmars (1995) reduced 3SUM to it via the cubic curve $a\mapsto(a,a^3)$, making it 3SUM-hard. Boris Aronov and Jean Cardinal, "Geometric Pattern Matching Reduces to k-SUM" (arXiv:2003.11890, 2020), state in Section 1: "Despite recent attempts [9, 13], it is still an open problem to find a subquadratic algorithm for GENERAL POSITION TESTING." Subquadratic algebraic-decision-tree and subquadratic-in-special-cases approaches exist (Chan 2018; Barba–Cardinal–Iacono–Langerman–Ooms–Solomon 2019), but no truly subquadratic word-RAM (or real-RAM) algorithm is known. On 5 October 2026 Josh Alman and Virginia Vassilevska Williams, "Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs" (arXiv:2610.06783), gave an $O(n^{1.9992})$ algorithm for 3SUM, refuting the 3SUM hypothesis; this removes the conditional 3SUM-hardness barrier, but because General Position Testing is only known to be 3SUM-hard (not 3SUM-equivalent), the refutation does not resolve it — a truly subquadratic algorithm for General Position Testing itself remains open. The nearest Boundless entry, Erde's lattice-point conjecture (CS-F-CG-0077), is a distinct combinatorial construction question.

## Sources

- [Geometric Pattern Matching Reduces to k-SUM](https://arxiv.org/abs/2003.11890)
- [Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs](https://arxiv.org/abs/2610.06783)
