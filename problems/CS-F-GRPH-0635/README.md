# List Equitable Total Coloring Conjecture

## Question

For a finite simple graph $G = (V, E)$, the *total graph* $T(G)$ has vertex set $V(G) \cup E(G)$, with two distinct elements adjacent in $T(G)$ iff they are adjacent vertices, incident vertex–edge pairs, or adjacent edges in $G$. A graph $H$ is *equitably $k$-choosable* if for every assignment of $k$-element color lists $L(x)$ to vertices $x \in V(H)$, there exists a proper coloring $c(x) \in L(x)$ using each color at most $\lceil |V(H)| / k \rceil$ times. Let $\Delta(G)$ denote the maximum degree of $G$ and $\chi_l(T(G))$ denote the list chromatic number of $T(G)$.

Does the **List Equitable Total Coloring Conjecture** (`arXiv:1803.07450v1`, Conjecture 9, Kaul–Mudrock–Pelsmajer 2018) hold for every simple graph $G$: is $T(G)$ equitably $k$-choosable whenever
$$k \ge \max\{\chi_l(T(G)),\, \Delta(G) + 2\}\,?$$

## Known

- **Background conjectures:** Unites Behzad's Total Coloring Conjecture ($\chi''(G) \le \Delta(G)+2$), Fu's (1994) Equitable Total Coloring Conjecture ($T(G)$ is equitably $k$-colorable for $k \ge \max\{\chi(T(G)), \Delta(G)+2\}$), Borodin–Kostochka–Woodall's List Total Coloring Conjecture ($\chi_l(T(G)) = \chi(T(G))$), and Kostochka–Pelsmajer–West's Equitable Choosability Conjecture.
- **Confirmed subclasses & sharpness:** Kaul, Mudrock, and Pelsmajer (`arXiv:1803.07450v1`, *Graphs and Combinatorics* 34, 2018) proved Conjecture 9 for all graphs satisfying $\Delta(G) \le 2$ (and trees with $\Delta(G) \le 3$, noting that Fu's family showing failure at $k = \Delta(G)+1$ makes the $\Delta(G)+2$ bound best possible). Mudrock, Marsh, and Wagstrom (`arXiv:1908.01657v1`) further verified Conjecture 9 for subdivisions of stars and generalized theta graphs; the general conjecture remains open.

From the abstract of arXiv:1803.07450: "In 1994, Fu conjectured that for any simple graph $G$, the total graph of $G$, $T(G)$, is equitably $k$-colorable whenever $k \geq \max\{\chi(T(G)), \Delta(G)+2\}$ where $\chi(T(G))$ is the chromatic number of the total graph of $G$ and $\Delta(G)$ is the maximum degree of $G$."

## Lean statement

Formalized in [TC1159.lean](../../Boundless/Problems/Curated/TC1159.lean) via:

- Canonical total graph elements [`TotalElem`](../../Boundless/Problems/Curated/TC1159.lean#L39-L42), adjacency [`totalAdj`](../../Boundless/Problems/Curated/TC1159.lean#L45-L51), and enumeration [`allTotalElems`](../../Boundless/Problems/Curated/TC1159.lean#L54-L61);
- Division-free equitable choosability predicate [`IsEquitablyTotalKChoosable`](../../Boundless/Problems/Curated/TC1159.lean#L84-L91) (`k * cnt < |V(T(G))| + k`);
- Target proposition [`TotalEquitableListColoringConjecture`](../../Boundless/Problems/Curated/TC1159.lean#L95-L100) and sanity witness [`sanity_K1_equitably_2_choosable`](../../Boundless/Problems/Curated/TC1159.lean#L104-L138).

## Sources

- Hemanshu Kaul, Jeffrey A. Mudrock, and Michael J. Pelsmajer, *Total Equitable List Coloring*, *Graphs and Combinatorics* 34 (2018) / [arXiv:1803.07450](https://arxiv.org/abs/1803.07450) (v1, March 2018, Abstract & Section 1.2 Conjecture 9).
- Jeffrey A. Mudrock, Max Marsh, and Tim Wagstrom, *On List Equitable Total Colorings of the Generalized Theta Graph*, [arXiv:1908.01657](https://arxiv.org/abs/1908.01657) (v1, August 2019).
