# Fixed-Parameter Tractability of p-L-Reconfiguration for Regular Languages

## Question

In combinatorial meta-reconfiguration, let $\varphi(X)$ be a first-order (or monadic second-order) logic formula with one free vertex-set variable $X$. A set $S \subseteq V(G)$ is $\varphi$-feasible in a graph $G$ if $G \models \varphi(S)$. Under the **token jumping** rule, two feasible sets $S_i, S_{i+1}$ are adjacent if $|S_i \setminus S_{i+1}| = |S_{i+1} \setminus S_i| = 1$ (moving one token to another vertex while preserving $|S_i| = k$).

When restricted to directed or uncolored paths $P = (V, E)$, a token configuration $U \subseteq V$ of size $k$ corresponds to a binary word $w \in \{0, 1\}^n$ of Hamming weight $k$, and $\varphi$-feasibility corresponds via Büchi–Elgot–Trakhtenbrot (for $\mathrm{MSO}$) or McNaughton–Papert / Straubing (for $\mathrm{FO}$) to membership in a regular language $L \subseteq \{0, 1\}^*$. In **$p$-$L$-Reconfiguration** (equivalently **$p$-$\varphi$-Reconfiguration** on uncolored paths), given a regular language $L \subseteq \{0, 1\}^*$ (via a DFA $M$) and two strings $s, t \in L$ of equal length $n$ and Hamming weight $k$, the problem asks whether $s$ can be transformed into $t$ by a sequence of token-jumping moves ($x_i = 1, y_i = 0, x_j = 0, y_j = 1$ for $i \neq j$, all other coordinates unchanged) staying inside $L$, parameterized by the number of tokens $k$.

**Open Problem (`LIPIcs.MFCS.2026.55`, Section 4, p. 10):** Is the parameterized variant $p$-$\varphi$-Reconfiguration on uncolored paths—or equivalently $p$-$L$-Reconfiguration for regular languages $L \subseteq \{0, 1\}^*$ under token jumping—fixed-parameter tractable (solvable in $f(k) \cdot n^{O(1)}$ time for every fixed regular language $L$)?

## Known

From the source abstract (DOI:10.4230/LIPIcs.MFCS.2026.55):

> "In this paper, we explore the limits of algorithmic meta-theorems for combinatorial reconfiguration on graphs and prove several intractability results for highly restricted cases, which tightly complement the positive results by Mouawad et al."


- **Unbounded tokens:** Eickmeyer et al. (`LIPIcs.MFCS.2026.55`, Theorem 3.1) prove that for unbounded $k$, there exists a fixed first-order (locally threshold testable) regular language $L \subseteq \{0, 1\}^*$ for which $L$-Reconfiguration on paths is $\mathrm{PSPACE}$-complete.
- **Colored paths and caterpillars (parameterized by $k$):** On paths colored over a fixed finite alphabet, $p$-$\varphi$-Reconfiguration is $\mathrm{W}[1]$-hard for a fixed $\mathrm{FO}$ formula $\varphi$ parameterized by $|X| = k$ (Theorem 4.1, strengthening to $\mathrm{XL}$-completeness via clique reconfiguration), and $\mathrm{FO}$-interpretations yield $\mathrm{W}[1]$-hardness on uncolored caterpillars parameterized by $k$ (Corollary 4.2).
- **Tractable classes:** By generalizing treedepth and cluster vertex deletion number, Eickmeyer et al. (`LIPIcs.MFCS.2026.55`, Theorem 4.10 & Corollary 4.5) show that $\mathrm{MSO}$ meta-reconfiguration is fixed-parameter tractable parameterized by $\mathrm{sd} + k + |\varphi|$ on graph classes of bounded shrub-depth $\mathrm{sd}$.
- Uncolored paths cannot encode multi-letter path orientations without additional structure, leaving the parameterized complexity of $p$-$\varphi$-Reconfiguration on uncolored paths (equivalently $p$-$L$-Reconfiguration over $\{0, 1\}^*$) open (`LIPIcs.MFCS.2026.55`, Section 1 p. 3 & Section 4 p. 10).

## Sources

- Kord Eickmeyer, Tatsuya Gima, Michael Lampis, Valia Mitsou, Edouard Nemery, Yota Otachi, Manolis Vasilakis, and Daniel Vaz, "Lower Bounds for Meta-Reconfiguration", in *51st International Symposium on Mathematical Foundations of Computer Science (MFCS 2026)*, LIPIcs Vol. 386, Article 55, pp. 55:1–55:21, Aug 2026, [LIPIcs.MFCS.2026.55](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2026.55), Sections 1, 2, 3, and 4.
