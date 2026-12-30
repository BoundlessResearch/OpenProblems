# MSO-Definability of the Fission Operation for Inductive Separation Logic of Relations

## Question

Is the fission graph transduction—the inverse of vertex fusion on simple hyper-graphs (c-graphs) used to relate canonical inductive models to general models in Separation Logic of Relations ($\mathrm{SLR}$)—definable as an $\mathrm{MSO}$-definable transduction in general (over bounded-treewidth classes using incidence-graph $\mathrm{MSO}$ with quantification over sets of vertices and edges)?

## Known

Bozga, Bueri, Iosif, and Zuleger (arXiv:2402.16150, Section 3 and Section 6) define any set of $\mathrm{SLR}$ models $\llbracket A \rrbracket_\Delta$ of a regular set of inductive definitions (SID) $\Delta$ as the image under a vertex-fusion operation $\mathrm{fus}$ of a regular hyperedge-replacement (hence $\mathrm{MSO}$-definable) set of canonical models. By Courcelle's Backwards Translation Theorem, expressing the inverse operation $\mathrm{fis}$ (fission, which splits vertices into distinct copies and redirects incident hyperedges) as an $\mathrm{MSO}$-definable transduction would immediately yield $\mathrm{MSO}$-definability of $\llbracket A \rrbracket_\Delta$.

In Appendix A, the authors prove that fission is **not** $\mathrm{MSO}_1$-definable when quantification is restricted to sets of vertices only, via a reduction to Hamiltonicity of balanced complete bipartite graphs $K_{n,n}$. Moreover, unrestricted $k$-copying $\mathrm{MSO}$ transductions cannot produce arbitrary superlinear vertex blowups on dense graphs, so the open question focuses on incidence-graph $\mathrm{MSO}$ (quantifying over both vertex sets and edge sets) on bounded-treewidth / sparse graph classes. Under the stronger hypothesis of *bounded fusionability* (guaranteed syntactically by *rigidity*), fission reduces to a bounded composition $\mathrm{fis}_k$ of $k$ elementary two-vertex fissions, which the authors show is $\mathrm{MSO}$-definable.

In the primary source ([arXiv:2402.16150](https://arxiv.org/abs/2402.16150)), the authors state verbatim: "If, moreover, there is a computable bound on the tree-widths of the graphs in each such set, the satisfiability and entailment problems are decidable, by Courcelle's Theorem."

## Sources

- Marius Bozga, Lucas Bueri, Radu Iosif, and Florian Zuleger, *Effective MSO-Definability for Tree-width Bounded Models of an Inductive Separation Logic of Relations*, arXiv:2402.16150v1 (Feb 2024), Section 3, Section 6, and Appendix A, https://arxiv.org/abs/2402.16150
