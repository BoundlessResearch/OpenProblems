# Superpolynomial Worst-Case Convergence of Best-Response Local Search Proportional Approval Voting (ls-PAV)

## Question

Can the best-response variant of local search Proportional Approval Voting (ls-PAV)—which repeatedly replaces a candidate in the current size-$k$ committee with an outside candidate to maximize the strict increase in the PAV score $\sum_{v=1}^n H(|W \cap A_v|)$—take superpolynomially many steps in the election size $(n + m)$ before reaching a local optimum?

## Known

From the source abstract (arXiv:2408.02300):

> "Selecting $k$ out of $m$ items based on the preferences of $n$ heterogeneous agents is a widely studied problem in algorithmic game theory."


- Computing an exact PAV committee is NP-hard, whereas local search PAV (ls-PAV) with an additive improvement threshold $\varepsilon = n / k^2$ converges in polynomial time and still guarantees Extended Justified Representation (EJR).
- Kraiczy and Elkind (ESA 2024) resolve the conjecture of Aziz et al. for unthresholded ($0^+$-)ls-PAV under adversarial swaps and under the lexicographic better-response pivoting rule, constructing elections where ls-PAV takes $\Omega(k^{\log k})$ (superpolynomially many) steps.
- However, their construction does not extend to best-response dynamics (always selecting a swap maximizing the PAV score gain). Empirical comparisons in the extended version (arXiv:2408.02300) do not resolve the worst-case theoretical complexity, leaving superpolynomial vs. polynomial worst-case convergence of best-response ls-PAV open.

## Sources

- Sonja Kraiczy and Edith Elkind, *A Lower Bound for Local Search Proportional Approval Voting*, ESA 2024, LIPIcs Vol. 308, Article 82, Section 1 (p. 82:4). https://drops.dagstuhl.de/storage/00lipics/lipics-vol308-esa2024/LIPIcs.ESA.2024.82/LIPIcs.ESA.2024.82.pdf
- Extended version: arXiv:2408.02300v1 (August 2024). https://arxiv.org/abs/2408.02300
