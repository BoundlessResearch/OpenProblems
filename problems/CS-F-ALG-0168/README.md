# Sub-Quadratic O(n^2 (log log n)^k / log n) Algorithm for Longest Common Increasing Subsequence

## Question

Given two sequences $A, B$ of length $n$ over a totally ordered alphabet, the **Longest Common Increasing Subsequence (LCIS)** problem asks for the maximum length $L$ of a strictly increasing sequence that appears as a subsequence of both $A$ and $B$.

Does there exist a constant $k$ and a $\Theta(\log n)$-bit Word-RAM algorithm that computes the exact LCIS length of two length-$n$ sequences in time
$$O\!\left(\frac{n^2 (\log \log n)^k}{\log n}\right)?$$

## Known

- Duraj (STACS 2020) broke the $O(n^2)$ barrier for LCIS by giving the first subquadratic algorithm, running in $O(n^2 (\log \log n)^2 / \log^{1/6} n)$ time using the significant pairs technique.
- In Section 5 (p. 41:16), Duraj conjectures: *"Taking all this into account, we conjecture that there is an $O(n^2 (\log \log n)^k / \log n)$ algorithm which uses the significant pairs technique."*
- Subsequent work improved the polylogarithmic savings: Agrawal and Gawrychowski (ISAAC 2020) achieved $O(n^2 \log \log n / \sqrt{\log n})$ time, and Agrawal (2022) improved the bound to $O(n^2 (\log \log n)^2 / \log^{2/3} n)$. Reaching a full $\log n$ factor speedup ($O(n^2 (\log \log n)^k / \log n)$) remains open.
- Under the Strong Exponential Time Hypothesis (SETH), no $O(n^{2-\varepsilon})$ algorithm exists for LCIS.

## Sources

- Lech Duraj, *A Sub-Quadratic Algorithm for the Longest Common Increasing Subsequence Problem*, STACS 2020, LIPIcs Vol. 154, Article 41, pp. 41:1–41:17 ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol154-stacs2020/LIPIcs.STACS.2020.41/LIPIcs.STACS.2020.41.pdf)).
- Anadi Agrawal and Paweł Gawrychowski, *A Faster Subquadratic Algorithm for the Longest Common Increasing Subsequence Problem*, ISAAC 2020, LIPIcs Vol. 181, pp. 4:1–4:12 ([DOI](https://doi.org/10.4230/LIPIcs.ISAAC.2020.4)).
