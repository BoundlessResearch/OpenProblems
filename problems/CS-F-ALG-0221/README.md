# Complexity n^{O(q)} for Directed Steiner Network on Minor-Free Graphs Parameterized by Terminals

## Question

In the **Directed Steiner Network** ($\mathrm{DSN}$) problem, we are given an edge-weighted directed graph $G = (V, A)$ with positive arc weights $w : A \to \mathbb{R}_+$ on $n = |V|$ vertices, a set of terminals $T \subseteq V$ with $q = |T|$, and a directed demand graph $R = (T, A(R))$ specifying terminal pairs $(s, t) \in A(R)$. The task is to find a minimum-weight subgraph $P \subseteq G$ that contains a directed path from $s$ to $t$ for every $(s, t) \in A(R)$. A directed graph $G$ excludes a fixed undirected graph $H$ as a minor if its underlying undirected graph does not contain $H$ as a minor.

**Open Problem (`arXiv:1802.08189v1` / `LIPIcs.STACS.2019.25`, Section 5):** When the underlying undirected graph of $G$ excludes a fixed minor $H$, is the $n^{O(q^{3/2})}$ running time for $\mathrm{DSN}$ parameterized by the number of terminals $q = |T|$ asymptotically optimal, or is it possible to design an $n^{O(q)}$-time algorithm in this case?

## Known

From the source abstract (arXiv:1802.08189):

> "In the Directed Steiner Network problem we are given an arc-weighted digraph $G$, a set of terminals $T \subseteq V(G)$, and an (unweighted) directed request graph $R$ with $V(R)=T$."


- On general directed graphs, Feldman and Ruhl (2006) solved $\mathrm{DSN}$ in $n^{O(|A(R)|)}$ time, which translates to $n^{O(q^2)}$ when parameterized by the number of terminals $q = |T|$; Eiben, Knop, Panolan, and Suchý (`arXiv:1802.08189v1`) proved a nearly matching ETH lower bound ruling out $f(q) n^{o(q^2 / \log q)}$ time for any computable $f$.
- For directed graphs whose underlying undirected graph embeds on a surface of Euler genus $g$, Eiben et al. (`arXiv:1802.08189v1`, Section 5) obtain an $n^{O(q)}$-time algorithm (more precisely $f(R) \cdot n^{O(c_g q)}$), and by modifying their approach for graphs excluding a fixed minor $H$, they achieve an $n^{O(q^{3/2})}$-time algorithm.
- Subsequent work includes a complete subexponential parameterized classification of restricted-demand $\mathcal{D}$-$\mathrm{DSN}$ on planar graphs by Galby et al. (ICALP 2024, `arXiv:2208.06015`) and online $\mathrm{DSN}$ hardness by Hoppenworth et al. (`arXiv:2609.22605`, 2026), while whether offline minor-free $\mathrm{DSN}$ admits an $n^{O(q)}$-time algorithm remains open.

## Sources

- Eduard Eiben, Dušan Knop, Fahad Panolan, and Ondřej Suchý, "Complexity of the Steiner Network Problem with Respect to the Number of Terminals", 36th International Symposium on Theoretical Aspects of Computer Science (STACS 2019), LIPIcs Vol. 126, Article 25, [arXiv:1802.08189v1](https://arxiv.org/abs/1802.08189), Feb 22, 2018, Sections 2 and 5.
- Esther Galby, Dániel Marx, Philipp Schepper, Roohani Sharma, and Prafullkumar Tale, "Subexponential Parameterized Directed Steiner Network Problems on Planar Graphs: a Complete Classification", ICALP 2024, [arXiv:2208.06015](https://arxiv.org/abs/2208.06015).
