# Is the treewidth meta problem decidable for ontology-mediated queries with guarded TGDs and UCQs?

## Question

An ontology-mediated query $Q=(\mathcal O,S,q)$ consists of a finite set $\mathcal O$ of guarded TGDs, a data schema $S$ (under the full-data-schema and bounded-arity conventions of arXiv:2101.03058v5) and a UCQ $q$; its answers on an $S$-database $D$ are the tuples over the active domain of $D$ that answer $q$ in every model of $\mathcal O$ containing $D$. Is there an algorithm that, given $Q\in(\mathrm G,\mathrm{UCQ})$ and $k\ge1$, decides whether some $Q'=(\mathcal O',S,q')\in(\mathrm G,\mathrm{UCQ})$ is equivalent to $Q$ (same answers on every $S$-database) and every CQ of $q'$ has treewidth at most $k$, the treewidth of a CQ being that of its Gaifman graph including the answer variables?

## Known

Feier, Lutz and Przybyłko (LMCS 19(3:16) 2023, doi:10.46298/lmcs-19(3:16)2023; ICDT 2021; arXiv:2101.03058v5), introduction: "We also observe that treewidth behaves differently in that modifying the ontology might result in smaller measures. Deciding the meta problem for the measure of treewidth is left open as an interesting and non-trivial open problem." They solve the meta problems for contract treewidth and starsize, where the ontology never needs to change, and for querying under constraints. Bounded semantic treewidth in this sense gives an FPTRAS for answer counting (Section 8, Theorem 8.1). For the evaluation measure of Barceló, Dalmau, Feier, Lutz and Pieris (PODS 2020, arXiv:1912.12442), where treewidth ignores the answer variables, deciding UCQ$_k$-equivalence of (G, UCQ) OMQs is 2ExpTime-complete for $k\ge\mathrm{ar}(S)-1$ (where $\mathrm{ar}(S)$ is the maximum relation arity of $S$); that result does not cover the measure with answer variables. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Answer Counting under Guarded TGDs](https://arxiv.org/abs/2101.03058)
- [Answer Counting under Guarded TGDs (LMCS 19(3:16), 2023)](https://doi.org/10.46298/lmcs-19(3:16)2023)
- [The Limits of Efficiency for Open- and Closed-World Query Evaluation Under Guarded TGDs](https://arxiv.org/abs/1912.12442)
