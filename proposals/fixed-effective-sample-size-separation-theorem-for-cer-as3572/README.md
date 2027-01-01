# Fixed Effective-Sample-Size Separation Theorem for Certified Selective Risk Control with Coverage Floors under Covariate Shift

## Question

Consider a certified selective NLP predictor operating under bounded-ratio covariate shift $w(x) = dQ(x)/dP(x) \in [w_{\min}, w_{\max}]$ that must simultaneously certify a target-domain automation coverage floor $\mathbb{P}_Q(\text{accept}) \ge \beta$ and a selection-conditioned error ceiling $\mathbb{P}_Q(\text{error} \mid \text{accept}) \le \alpha$ using $n_P$ labeled source samples and $n_Q$ unlabeled target samples. Liu, Qiao, Zhang, and Chen (arXiv:2608.10893v1) prove a two-resource Floor Certification Map showing that sample complexity tracks a localized accepted-region functional rather than global effective sample size $\mathrm{ESS}(Q \| P)$, while explicitly leaving a fixed-ESS separation theorem open. Prove or disprove a sharp fixed-ESS separation theorem: construct an explicit family of bounded-ratio covariate-shift instances $(P_m, Q_m)$ with identical global effective sample size $\mathrm{ESS}(Q_m \| P_m) = E_0$ and identical feasibility margin $\gamma_0 > 0$, such that the minimax labeled-source sample complexity $n_P^*(P_m, Q_m; \alpha, \beta)$ diverges across the family strictly according to the localized accepted-region functional, and characterize the exact necessary and sufficient nuisance-estimation cost under unknown importance weights.

## Known

Deploying language models in high-stakes question answering and decision pipelines requires certifying both selective accuracy and minimum automation coverage under domain shift (such as SQuAD-to-NewsQA transfer). Liu et al. (arXiv:2608.10893v1, Aug 2026) establish the Floor Certification Map and explicitly leave open a fixed-ESS separation theorem distinguishing localized accepted-region complexity from global ESS.

As stated in the primary source: "Complexity tracks a localized accepted-region functional, not global effective sample size (ESS), on both sides, though a fixed-ESS separation theorem is left open; both lower-bound axes vanish as \beta\to0, so the floor creates the map."

## Sources

- [Certify or Refuse: A Cross-Model Map for Selective Risk Control with Coverage Floors under Covariate Shift (arXiv:2608.10893)](https://arxiv.org/abs/2608.10893)
