# Can the compactness gap for agnostic transductive learning with improper metric losses exceed $2$?

## Question

In transductive learning a class $\mathcal H$ over a domain $X$ with label space $(Y,d)$ and loss given by a metric $d$ is learnable with sample complexity $m$ if some learner, shown $m$ labelled points and one unlabelled point, keeps its leave-one-out excess risk over $\mathcal H$ at most $\varepsilon$. The class is compact, i.e. it is learnable with sample complexity $m$ if and only if all of its finite projections are. For realizable learning with an improper metric loss exact compactness can fail, but full-class and finite-projection sample complexities differ by at most a factor of $2$, and this factor is tight. In the agnostic case, can the compactness gap strictly exceed $2$ -- is there a class whose finite projections are all learnable with $m$ samples while the full class is not agnostically learnable with $2m+1$ samples?

## Known

Julian Asilis, Siddartha Devic, Shaddin Dughmi, Vatsal Sharan and Shang-Hua Teng ("Transductive Learning Is Compact", arXiv:2402.10360, NeurIPS "2024") prove that transductive learning is compact for realizable and agnostic learning with any proper metric loss and any continuous loss on a compact space, and that for realizable learning with improper metric losses exact compactness can fail with matching upper and lower bounds showing a factor-$2$ gap (tight). For the agnostic case they prove only the lower bound and state verbatim: "We conjecture that larger gaps are possible for the agnostic case." Via the equivalence between PAC and transductive sample complexities the results transfer to PAC learning. Later transductive-learning work (on PAC equivalence, and 2026 papers on multiclass and oracle-efficient transductive learning) does not settle the agnostic gap. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Transductive Learning Is Compact](https://arxiv.org/abs/2402.10360)
