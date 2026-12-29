# Height-and-Dimension Complexity Classification of Annotated Conjunctive Queries under Insertion-Only Updates

## Question

For dynamic maintenance of self-join-free annotated conjunctive queries (CQs) over a strictly monotone positive commutative semiring $\mathcal{K}$ under **insertion-only** tuple updates with $O(1)$-delay enumeration, provide a tight complexity classification for all free-connex (and general) annotated CQs parameterized by their structural **height** $h$ and **dimension** $d$ (as defined via generalized free-connex join trees).

Specifically, beyond the concrete path and star lower-bound families (which establish $\Omega(|D|^{(h-1)/h - \epsilon})$ and $\Omega(|D|^{(d-1)/d - \epsilon})$ conditional lower bounds under the combinatorial $k$-clique and $\mathrm{OuMv}_k$ conjectures), what is the exact matching upper and lower update-time exponent for arbitrary free-connex non-strong-connex annotated CQs of given height $h$ and dimension $d$?

## Known

- Wang and Hu (*Answering Conjunctive Queries with Aggregations under Updates*, `arXiv:2607.23881v2`, July/September 2026) prove a complete $O(1)$ vs. $\Omega(|D|^{1/2-\epsilon})$ dichotomy under insertion-only updates for strictly monotone semirings (including the sum-product, bag, tropical, and fuzzy semirings): a free-connex CQ admits $O(1)$ amortized insertion-only maintenance iff it is **strong-connex** (falling strictly between $q$-hierarchical and free-connex).
- In Section 4.3 (*Extensions to Larger Heights and Dimensions*, `sum-product.tex`), Wang and Hu lift the Boolean height/dimension framework of Wang (PODS 2026 / `arXiv:2603.14754v2`) to concrete path and star annotated query families (`Lemmas 13–15`), establishing conditional lower bounds up to $|D|^{(h-1)/h - \epsilon}$ and $|D|^{(d-1)/d - \epsilon}$, and explicitly write verbatim: *"The bounds concern these path and star families; a classification of all annotated CQs by height and dimension remains open."*
- Parallel work by Chmielewski, Draghici, Olteanu, and Zhang (*The Role of Semirings in Incremental View Maintenance*, `arXiv:2606.07795v2`, June/September 2026) introduces *p-hierarchical* CQs (coinciding with strong-connex CQs within free-connex CQs) and characterizes $O(1)$ vs. $\Omega(|D|^{1/2-\epsilon})$ insertion-only maintenance, without classifying higher heights and dimensions.
- Distinct from `CS-E-DB-0040` (`arXiv:2603.14754v2`), which studies unweighted (Boolean/set-semantics) free-connex CQs under arbitrary *insertions and deletions* (where free-connex insertion-only CQs are all $O(1)$-maintainable).

## Sources

- **Primary source:** Qichen Wang and Xiao Hu (2026), *Answering Conjunctive Queries with Aggregations under Updates*, `arXiv:2607.23881v2`, Sections 1, 2, and 4.3 ([arXiv:2607.23881](https://arxiv.org/abs/2607.23881)).
- **Related context:** Eden Chmielewski, Andrei Draghici, Dan Olteanu, and Haozhe Zhang (2026), *The Role of Semirings in Incremental View Maintenance* ([arXiv:2606.07795](https://arxiv.org/abs/2606.07795)); Qichen Wang (PODS 2026), *Towards Parameterized Hardness on Maintaining Conjunctive Queries* ([arXiv:2603.14754](https://arxiv.org/abs/2603.14754)).
