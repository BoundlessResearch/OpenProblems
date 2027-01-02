# Causal Separation of Trace Validity and Semantic Policy Concentration in RLVR Reasoning Search

## Question

Saha, Sharma, Chaturvedi, and Asher (arXiv:2608.02867v2, Nov 2026) introduce controlled maze-solving probes and BODHI-TREEs (grouping mathematical reasoning segments by semantic equivalence) to evaluate test-time exploration in LLMs trained with reinforcement learning from verifiable rewards (RLVR), finding lower semantic candidate preference entropy and fewer distinct semantic branches under equal sampling budgets alongside stronger constraint adherence, backtracking, and recovery from distracting steps. Formalize and prove or refute their mechanistic separation conjecture in a structured search/planning MDP with semantic equivalence classes $\mathcal{T}/\sim$: derive exact conditions on policy-gradient RLVR updates under which pass@$k$ gains at small $k$ are strictly attributable to increased valid-trace transition mass while KL-regularized policy concentration provably contracts semantic tree entropy $H_{\mathrm{sem}}(\pi_\theta)$ and induces a pass@$k$ crossover at large $k$, and characterize whether any reward-shaping or diversity regularizer can simultaneously maximize trace validity without collapsing semantic branching.

## Known

Resolving whether RLVR expands underlying search/planning competence or sharpens valid trajectories at the expense of semantic diversity directly governs test-time compute scaling for automated theorem proving and scientific reasoning agents.

As stated in the primary source: "We conjecture that improved trace validity drives RLVR's sampling-efficiency gains, while policy concentration reduces rollout diversity."

## Sources

- [BODHI: Do LLMs Branch Out and Discover Heterogeneous Inferences? (arXiv:2608.02867)](https://arxiv.org/abs/2608.02867)
