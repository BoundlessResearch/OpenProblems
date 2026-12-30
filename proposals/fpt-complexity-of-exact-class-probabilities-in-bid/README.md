# FPT Complexity of Exact Class Probabilities in BID Probabilistic Databases by Incidence Treewidth

## Question

In a Block-Independent Disjoint (BID) probabilistic database, we are given $n$ independent blocks $B = \{B_1, \dots, B_n\}$, $m$ feasible tuple types $T = \{t_1, \dots, t_m\}$, exact rational probabilities $p_{ij} = \Pr(B_i = t_j)$ encoded in binary with $\sum_{j=1}^m p_{ij} = 1$ for every block $B_i$, and a target multiplicity vector $\mathbf{k} = (k_1, \dots, k_m)$ with $\sum_{j=1}^m k_j = n$. The $\textsc{ClassProb}$ problem asks for the exact probability $\Pr(C_{\mathbf{k}})$ that the realized multiset of tuple types matches $\mathbf{k}$. Let $H = (B \cup T, E)$ be the bipartite block-tuple incidence graph with $(B_i, t_j) \in E \iff p_{ij} > 0$, and let $\operatorname{tw}(H)$ be its treewidth.

In the absence of compatibility constraints between block realizations, is computing exact class probabilities ($\textsc{ClassProb}$) fixed-parameter tractable (FPT) parameterized by the treewidth $\operatorname{tw}(H)$ of the incidence graph?

> "Finally, we show that augmenting the problem with certain compatibility constraints between block realizations renders it $\#\mathsf{XLP}$- and $\#\mathsf{XALP}$-hard parameterized by pathwidth and treewidth respectively, ruling out $\mathsf{FPT}$ algorithms under standard assumptions. We leave as an open question whether this also holds in the absence of compatibility constraints."
> — Sotiris Kanellopoulos, Ioannis Koutras, and Aris Pagourtzis, *The Complexity of Computing Class Probabilities in BID Probabilistic Databases* (`arXiv:2609.21245v2`, Abstract & Section 6).

The formalization in [DB968.lean](../../Boundless/Problems/Curated/DB968.lean) defines exact BID instances [`BIDDatabase`](../../Boundless/Problems/Curated/DB968.lean#L95), exact scaled class probabilities [`BIDDatabase.exactClassProb`](../../Boundless/Problems/Curated/DB968.lean#L121), rooted incidence-graph tree decompositions with exact connected-subtree running intersection [`IncidenceTreeDecomp`](../../Boundless/Problems/Curated/DB968.lean#L127), full prefix-free binary encoding [`encodeBIDBitQuery`](../../Boundless/Problems/Curated/DB968.lean#L151), and treewidth-parameterized FPT computability [`BIDClassProbabilitiesFPTByTreewidth`](../../Boundless/Problems/Curated/DB968.lean#L168), along with sanity proofs [`sanity_sampleBID_prob`](../../Boundless/Problems/Curated/DB968.lean#L198) and [`sanity_sampleBID_tw1`](../../Boundless/Problems/Curated/DB968.lean#L204).

## Known

- Kanellopoulos, Koutras, and Pagourtzis (`arXiv:2609.21245v2`, SOFSEM 2027) prove that $\textsc{ClassProb}$ is $\#\mathsf{P}$-hard even on highly restricted instances, admits an FPRAS, and lies in $\mathsf{XP}$ when parameterized by the number of tuple types $m$ or by the treewidth $\operatorname{tw}(H)$ of the incidence graph (noting $\operatorname{tw}(H) \le \min(n, m)$).
- When augmented with compatibility constraints between block realizations ($\textsc{CompClassProb}$), the problem becomes $\#\mathsf{XLP}$-hard parameterized by pathwidth and $\#\mathsf{XALP}$-hard parameterized by treewidth, ruling out FPT algorithms under standard assumptions. Whether $\textsc{ClassProb}$ without compatibility constraints is FPT parameterized by $\operatorname{tw}(H)$ (or $\operatorname{pw}(H)$) remains open (Section 6).

From the abstract of arXiv:2609.21245: "We study the problem of computing class probabilities in block-independent disjoint (BID) probabilistic databases."

## Sources

- Sotiris Kanellopoulos, Ioannis Koutras, and Aris Pagourtzis, *The Complexity of Computing Class Probabilities in BID Probabilistic Databases*, SOFSEM 2027 / `arXiv:2609.21245v2` [cs.DS], 22 Nov 2026, https://arxiv.org/abs/2609.21245.
