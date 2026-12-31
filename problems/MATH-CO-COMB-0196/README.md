# Existence of Strong Threshold Bipartite Graphs with Linear Threshold and Linear Right-Part Count

## Question

In the threshold-graph composition framework of Li, Lin, and Liu (ICALP 2024, Section 1.2) and Lin, Ren, Sun, and Wang (STOC 2023), a *strong threshold bipartite graph* $T = (A \dot{\cup} B, E_T)$ with parameters $(k, m, h, \varepsilon)$ (for a constant $\varepsilon \in (0, 1)$ and left-part size $n = |A_i|$, with right-side size $|B|$ polynomial in $n$ or $f(k)n^{o(k)}$ as required for parameterized ETH reductions) satisfies:

1. $A = A_1 \dot{\cup} A_2 \dot{\cup} \cdots \dot{\cup} A_k$ and $B = B_1 \dot{\cup} B_2 \dot{\cup} \cdots \dot{\cup} B_m$.
2. For every choice $a_1 \in A_1, \dots, a_k \in A_k$ and every $i \in [m]$, the vertices $a_1, \dots, a_k$ have a common neighbor in $B_i$.
3. For every $X \subseteq A$ and $I \subseteq [m]$ with $|I| \ge \varepsilon m$, if for every $i \in I$ there exists $b_i \in B_i$ having at least $k + 1$ neighbors in $X$, then $|X| > h$.

Does there exist a construction of such strong threshold bipartite graphs (of polynomial/subexponential size suitable for the gap-creating reduction) achieving both $h = \Omega(k)$ and $m = O(k)$, or can it be proved that no such graphs exist?

## Known

From the source abstract (DOI:10.4230/LIPIcs.ICALP.2024.107):

> "In this paper we present a new gap-creating randomized self-reduction for the parameterized Maximum Likelihood Decoding problem over 𝔽_p (k-MLD_p)."


- Threshold graphs and strong threshold graphs are the core combinatorial objects in parameterized hardness-of-approximation reductions for $k$-Biclique, $k$-DominatingSet, $k$-SetCover, $k$-MLD (Maximum Likelihood Decoding), and $k$-NCP (Nearest Codeword Problem).
- Existing constructions build strong threshold graphs from error-correcting codes with large relative distance via the $\varepsilon$-collision number $\mathrm{Col}_\varepsilon(C)$ (Karthik and Navon, 2021; Lin, Ren, Sun, and Wang, STOC 2023).
- Li, Lin, and Liu (ICALP 2024) bypassed a previous barrier in bounding collision numbers solely from relative distance, yielding improved ETH lower bounds of $f(k)n^{\Omega(k / \log k)}$ for $(3/2 - \varepsilon)$-approximating $k$-MLD and $f(k)n^{\Omega(k^{\varepsilon})}$ for constant-factor approximating $k$-NCP.
- Achieving $h = \Omega(k)$ simultaneously with $m = O(k)$ would eliminate the remaining parameter blow-up in the gap-creation step and yield tight $f(k)n^{\Omega(k)}$ ETH lower bounds, whereas proving non-existence would reveal a fundamental limitation of the strong threshold graph composition method.

## Sources

- Shuangle Li, Bingkai Lin, and Yuwei Liu, *Improved Lower Bounds for Approximating Parameterized Nearest Codeword and Related Problems Under ETH*, ICALP 2024, LIPIcs Vol. 297, Open Problem 35 (p. 107:17): "Give a better construction of strong threshold graph in Section 1.2 with $h = \Omega(k)$ and $m = O(k)$, or show that such graphs do not exist." [https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.107/LIPIcs.ICALP.2024.107.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.107/LIPIcs.ICALP.2024.107.pdf)
