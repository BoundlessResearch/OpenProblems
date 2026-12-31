# Strict Factor Bound m < 2z Relating Lyndon Runs and Overlapping LZ77 Factorizations

## Question

Let $\Sigma$ be a totally ordered alphabet, and let $w \in \Sigma^+$ be any non-empty string. Let $w = f_1^{e_1} f_2^{e_2} \cdots f_m^{e_m}$ be the unique Lyndon factorization of $w$ into Lyndon runs, where each $f_i \in \Sigma^+$ is a Lyndon word (lexicographically strictly smaller than all of its non-empty proper suffixes), $e_i \ge 1$, and $f_1 \succ f_2 \succ \cdots \succ f_m$, so $m$ is the number of Lyndon runs. Let $w = p_1 p_2 \cdots p_z$ be the overlapping Lempel–Ziv (LZ77) factorization of $w$ of size $z$, where each phrase $p_i$ is either a single character not appearing in $p_1 \cdots p_{i-1}$ or the longest prefix of $p_i \cdots p_z$ having another occurrence in $w$ starting strictly to the left of $p_i$.

Does the strict inequality $m < 2z$ hold for every non-empty string $w$?

## Known

- **Non-overlapping LZ77 bound (Kärkkäinen et al., STACS 2017):** Letting $z_{\mathrm{no}}$ denote the size of the *non-overlapping* LZ77 factorization (where any non-fresh phrase $p_i$ must occur wholly within $p_1 \cdots p_{i-1}$), Kärkkäinen, Kempa, Nakashima, Puglisi, and Shur proved that $m < 2z_{\mathrm{no}}$ holds for every string, and constructed families with $m = z_{\mathrm{no}} + \Theta(\sqrt{z_{\mathrm{no}}})$.
- **Separation between $z$ and $z_{\mathrm{no}}$:** Overlapping LZ77 can be asymptotically smaller than non-overlapping LZ77 by a logarithmic factor; for example, on $w = a^n$, $z = 2$ while $z_{\mathrm{no}} = \Theta(\log n)$. Thus $m < 2z_{\mathrm{no}}$ does not imply a constant-factor bound in terms of $z$.
- **Overlapping $4z$ upper bound (Urabe et al., CPM 2019, Theorem 1):** Urabe, Nakashima, Inenaga, Bannai, and Takeda adapted the domain/subdomain and $p$-group framework of Kärkkäinen et al. to overlapping LZ77 (overcoming the failure of non-overlapping Corollary 17) and proved that $m < 4z$ holds for every string $w$.
- **Status through 2026:** Recent literature on bijective BWT and repetitiveness measures (e.g., *Bijective BWT Based Compression Schemes*, TOCS 2026) continues to apply the $m < 4z$ bound of Lemma 1 directly, leaving the conjectured factor-of-2 bound $m < 2z$ open.

In the primary source ([arXiv:1611.08898](https://arxiv.org/abs/1611.08898)), the authors state verbatim: "Lyndon factorization and Lempel-Ziv (LZ) factorization are both important tools for analysing the structure and complexity of strings, but their combinatorial structure is very different."

## Sources

- Yuki Urabe, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, and Masayuki Takeda, *On the Size of Overlapping Lempel-Ziv and Lyndon Factorizations*, 30th Annual Symposium on Combinatorial Pattern Matching (CPM 2019), LIPIcs Vol. 128, Article 29, pp. 29:1–29:11, Section 5: https://drops.dagstuhl.de/storage/00lipics/lipics-vol128-cpm2019/LIPIcs.CPM.2019.29/LIPIcs.CPM.2019.29.pdf
- Juha Kärkkäinen, Dominik Kempa, Yuto Nakashima, Simon J. Puglisi, and Arseny M. Shur, *On the Size of Lempel-Ziv and Lyndon Factorizations*, STACS 2017, LIPIcs Vol. 66, Article 45, pp. 45:1–45:13: https://arxiv.org/abs/1611.08898
