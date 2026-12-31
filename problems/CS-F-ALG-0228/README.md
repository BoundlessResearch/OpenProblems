# Strongly Subcubic O(n^(3-ε))-Time Computation of Restricted Approximate Covers and Seeds under Hamming Distance

## Question

Let $T$ be a string of length $n$. Under Hamming distance $d_H$, a string $C$ is a **$k$-approximate cover** of $T$ if every position of $T$ lies within a substring of length $|C|$ at Hamming distance at most $k$ from $C$, and $C$ is a **$k$-approximate seed** of $T$ if $C$ is a $k$-approximate cover of some superstring $U$ containing $T$ (with $|C| < |T|$). In the **Restricted Approximate Covers / Seeds** problems (Sim, Park, Kim, and Lee 2002; Christodoulakis, Iliopoulos, Park, and Sim 2005), one is given $T$ and must compute, for every factor $C$ of $T$, the smallest integer $k$ such that $C$ is a $k$-approximate cover (respectively, $k$-approximate seed) of $T$ under Hamming distance.

Can restricted approximate covers or restricted approximate seeds under Hamming distance be computed in strongly subcubic $O(n^{3 - \varepsilon})$ time for any constant $\varepsilon > 0$ (or is there a cubic conditional lower bound)?

## Known

From the source abstract (arXiv:2005.06329):

> "Quasiperiodicity in strings was introduced almost 30 years ago as an extension of string periodicity."


- **Cubic baseline and $k$-restricted speedup (Kędzierski and Radoszewski, CPM 2020 / *Algorithmica* 2022):** Sim et al. (2002) and Christodoulakis et al. (2005) solve restricted approximate covers and seeds in $O(n^3)$ time (even $O(n^4)$ in some earlier variants). For a *single* fixed error threshold $k$, Kędzierski and Radoszewski (CPM 2020, Section 3, Corollary 5) compute the exact Hamming $k$-coverage of every factor of $T$ in $O(n^2)$ time; however, minimizing $k$ over all $O(n^2)$ factors $C$ of $T$ still takes $O(n^3)$ time overall (and under edit distance, their algorithms also require $\Omega(n^3)$ time).
- **NP-hardness of general (unrestricted) approximate covers and seeds:** When $C$ is not restricted to be a factor of $T$, Kędzierski and Radoszewski (CPM 2020, Theorems 16 and 18) prove that General $k$-Approximate Cover and General $k$-Approximate Seed under Hamming distance are $\mathrm{NP}$-complete even over a binary alphabet.
- **Subcubic barrier remains open (2020--2026):** No $O(n^{3-\varepsilon})$ algorithm and no matching SETH/3SUM/APSP cubic conditional lower bound is known for restricted approximate covers or seeds under Hamming distance (confirmed open in *Algorithmica* 2022 and Mhaskar and Smyth's 2022 survey).
- **Lean 4 formalization note:** Staged prose-only; the supplied the mathematical statement (`db1116_approx_covers_subcubic_open`) relies on an unverified external `WordRAM` module, masks unbounded `Nat` characters modulo $2^w$, permits $|C| = |T|$ violating proper-cover definitions, outputs the minimum error only for a single queried length $m$ instead of all factors $C$ of $T$, and omits restricted approximate seeds.

## Sources

- Aleksander Kędzierski and Jakub Radoszewski, *k-Approximate Quasiperiodicity under Hamming and Edit Distance*, 31st Annual Symposium on Combinatorial Pattern Matching (CPM 2020), LIPIcs Vol. 161, Article 18, pp. 18:1--18:15, DOI [`10.4230/LIPIcs.CPM.2020.18`](https://doi.org/10.4230/LIPIcs.CPM.2020.18), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol161-cpm2020/LIPIcs.CPM.2020.18/LIPIcs.CPM.2020.18.pdf), [`arXiv:2005.06329v1`](https://arxiv.org/abs/2005.06329); journal version in *Algorithmica* 84(3) (2022), pp. 566--589.
- Manolis Christodoulakis, Costas S. Iliopoulos, Kunsoo Park, and Jeong Seop Sim, *Approximate seeds of strings*, *Journal of Automata, Languages and Combinatorics* 10(5/6) (2005), pp. 609--626, DOI [`10.25596/jalc-2005-609`](https://doi.org/10.25596/jalc-2005-609).
- Jeong Seop Sim, Kunsoo Park, Sung-Ryul Kim, and Jee-Soo Lee, *Finding approximate covers of strings*, *Journal of Korea Information Science Society* 29(1) (2002), pp. 16--21.
- Neerja Mhaskar and W. F. Smyth, *String covering: A survey*, *Fundamenta Informaticae* 190(1) (2022), pp. 17--45, DOI [`10.3233/FI-222164`](https://doi.org/10.3233/FI-222164).
