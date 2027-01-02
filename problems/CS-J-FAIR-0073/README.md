# Causal Separation of Pretraining-Distribution vs. Alignment-Stage Sources of Counterfactual Pronoun and Gender Disparity in LLMs

## Question

Evaluating 14,850 counterfactually matched ETHICS sentences across six LLM families, Fernandes, Santos, and Vaz-de-Melo (arXiv:2603.13636v1, LREC 2026) document large, statistically significant Statistical Parity Difference (SPD) disparities driven solely by grammatical person, number, and gender-pronoun substitutions on semantically equivalent inputs. Formalize and resolve their causal attribution conjecture in a two-stage pretraining-plus-RLHF/DPO alignment model: (1) establish identifiability conditions and an attribution decomposition quantifying the exact fraction of counterfactual SPD attributable to pretraining corpus skew versus preference-optimization alignment objectives; and (2) prove tight sample-complexity and accuracy-fairness trade-off bounds for counterfactual-invariance alignment interventions that bound worst-case group SPD below $\epsilon$ across all grammatical-person and pronoun equivalence classes.

## Known

As LLMs serve as automated judges in scientific peer review, clinical triage, and policy evaluation, provably separating pretraining vs. alignment bias sources is essential for auditable fairness interventions.

As stated in the primary source: "We conjecture that these patterns reflect distributional and alignment biases learned during training, emphasizing the need for targeted fairness interventions in moral LLM applications."

## Sources

- [Widespread Gender and Pronoun Bias in Moral Judgments Across LLMs (arXiv:2603.13636)](https://arxiv.org/abs/2603.13636)
