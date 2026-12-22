# Does Weighted Chordal Vertex Deletion admit a constant-factor approximation?

## Question

Given a finite simple undirected graph $G = (V, E)$ and non-negative rational (equivalently non-negative integer) vertex weights $w : V \to \mathbb{Q}_{\ge 0}$ encoded in binary, the Weighted Chordal Vertex Deletion problem asks for a minimum-weight vertex subset $S \subseteq V$ such that $G - S$ is chordal (contains no induced cycle of length $\ge 4$). Does there exist a polynomial-time algorithm (deterministic or randomized) that outputs a chordal deletion set of weight at most $\alpha \cdot \mathrm{OPT}$ for some universal constant $\alpha \ge 1$?

## Known

Jungho Ahn, Eun Jung Kim, and Euiwoong Lee ("Towards constant-factor approximation for chordal / distance-hereditary vertex deletion", ISAAC 2020, LIPIcs Vol. 181, pp. 62:1–62:16, doi:10.4230/LIPIcs.ISAAC.2020.62; journal version *Algorithmica* 84:2106–2133, 2022; arXiv:2009.00809) state verbatim in the Abstract: *"Block graphs, 3-leaf power graphs, and interval graphs are known to admit constant-factor approximation algorithms, but the question is open for chordal graphs and distance-hereditary graphs."* Immediately following this sentence in the Abstract, they note that they resolve the problem for *ptolemaic* graphs (the intersection of chordal and distance-hereditary graphs), leaving both chordal and distance-hereditary vertex deletion open.

For **Weighted** Chordal Vertex Deletion, the best known polynomial-time approximation ratio is $O(\log^2 n)$, due to Akanksha Agrawal, Daniel Lokshtanov, Pranabendu Misra, Saket Saurabh, and Meirav Zehavi (APPROX 2018, doi:10.4230/LIPIcs.APPROX-RANDOM.2018.1; *ACM Trans. Algorithms* 16(4), 2020; arXiv:1707.04908). For **unweighted** Chordal Vertex Deletion, Eun Jung Kim and O-joung Kwon (*JCTB* 145:65–112, 2020; arXiv:1711.00667) also achieve an $O(\mathrm{OPT}\log\mathrm{OPT})$ bound (in addition to $O(\log^2 n)$). arXiv and web searches through December 2026 (including checking related 2025–2026 deletion papers such as arXiv:2501.14461, *Algorithmica* 87(5) 2025, and arXiv:2611.28948) found no constant-factor approximation for weighted or unweighted Chordal Vertex Deletion. Distinct from site entries `CS-F-ALG-0109` (single-exponential FPT) and `CS-F-ALG-0115` (an $\mathrm{OPT}_{\mathrm{WVC}} + \mathrm{OPT}_{\mathrm{ChVD}}$ vertex-cover bound).

## Sources

- [Towards constant-factor approximation for chordal / distance-hereditary vertex deletion (arXiv:2009.00809)](https://arxiv.org/abs/2009.00809)
- [ISAAC 2020 Proceedings (doi:10.4230/LIPIcs.ISAAC.2020.62)](https://doi.org/10.4230/LIPIcs.ISAAC.2020.62)
- [Agrawal, Lokshtanov, Misra, Saurabh & Zehavi (APPROX 2018, doi:10.4230/LIPIcs.APPROX-RANDOM.2018.1)](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2018.1)
- [Kim & Kwon, JCTB 145:65–112, 2020 (arXiv:1711.00667)](https://arxiv.org/abs/1711.00667)
