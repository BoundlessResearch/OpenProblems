# LLM-2 · When does a synthetic effect transport?

Bin Huang (@benny108). OpenAI Codex assisted with the model, derivation, writing and Lean checks. This proposal formalizes [Boundless Research CS-H-CI-0100](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0100.json). The catalogue asks for bias bounds for ATE and CATE under text–data misspecification. It leaves the uncertainty class open.

## Estimand and observations

Index a finite list of pre-treatment profiles by i. A profile represents a text prompt or stratum used to simulate a respondent. The two arms have the same meaning in simulation and in the target population. Let m_b(i) be the LLM-generated mean under intervention b and y_b(i) the corresponding real potential-outcome mean. All means lie in [0,1]. The estimand under profile weights w is the weighted average of y_1(i)−y_0(i). These are interventional means. Applying the result to observational regressions requires a separate identification argument.

Use the entire population as the group for ATE. For CATE, choose any nonempty pre-treatment subgroup and supply its conditional nominal law q. This includes singleton profiles. The source calibration law s remains global. In arm b the allowed errors satisfy

    Σ_i s_i |y_b(i) − m_b(i)| ≤ ε_b.

These budgets must be justified externally, for example by validation data. A profile with zero source mass incurs no charge. The true conditional population law is (1−ρ)q + ρv, where v is any probability distribution on the group. This contamination model handles changes in profile frequencies, including positive mass on profiles unseen in training. It is a specific sensitivity model, narrower than unrestricted shifts at small ρ. The arm budgets also allow differences within profiles. All inputs and witnesses use rational numbers.

The reported synthetic contrast e can be the source-weighted contrast, a standardized estimate, or any fixed output of an estimation procedure. The bound concerns its signed discrepancy from the population estimand conditional on the supplied summary. Sampling uncertainty in the summary is outside this model.

## Decision rule

For each in-group profile j, put all contaminating mass at j and write w for that mixture. Form the finite price set containing zero and every w_i/s_i with positive s_i. For each direction, take the minimum of certificate over two independent prices from this set. Take the maximum of these minima over j. Call the two results B₊ and B₋. The sharp effect endpoints are e−B₋ and e+B₊. The worst absolute error is max(B₊, B₋). Thus transport within tolerance δ for every compatible population holds exactly when both bounds are at most δ. A signed bound may be negative.

For example, let s=q=(1,0), both generated arms equal zero, ε₀=ε₁=0, and e=0. The second profile can have either extreme treatment effect. Even perfect calibration on the source leaves sharp endpoints −ρ and ρ. With a single supported profile, generated means 3/4 and 1/4 for treatment and control, e=1/2 and both budgets 1/8, the endpoints are 1/4 and 3/4.

## Mathematical argument for review

Fix a sign and a contamination vertex. To maximize that signed contrast, raise the first arm and lower the opposite arm. The two adjustments are independent. Each optimization has the form

    maximize Σ_i w_i x_i subject to 0 ≤ x_i ≤ a_i and Σ_i s_i x_i ≤ ε.

The upward capacities are 1−m_b and the downward capacities are m_{1−b}. Moving in the opposite direction cannot improve the objective and consumes calibration budget. For any nonnegative price r, the value is bounded above by

    r ε + Σ_i a_i max(0,w_i − r s_i).

To attain equality, fill the zero-cost coordinates and then the positive-cost coordinates in decreasing order of w_i/s_i. Stop at the first unaffordable full increment and spend the remainder there. Choose that coordinate's ratio as the price. Higher ratios have filled capacities, lower ratios have zero increments and ties can split the remaining budget. If all capacities fit, use price zero. This also handles zero budgets and zero target weights. Rational inputs yield rational witnesses. The two arm optima combine into one admissible surface.

For a fixed response surface, the bias is affine in v, so it is a convex combination of the vertex biases. The largest vertex optimum bounds every admissible pair and is attained by that vertex and its optimizing surface. This order of maximization keeps the same target law for both arms. Optimizing target weights independently for treatment and control could give incompatible witnesses.

## Related work and scope

[Persson, Schultzberg and Ankargren](https://arxiv.org/abs/2606.17165) study LLM-based A/B tests, surrogate calibration and limited overlap. This proposal instead specifies an explicit joint uncertainty class and requests exact two-sided endpoints for each supplied summary. [Long, Schuster and Piché](https://arxiv.org/abs/2303.05279), cited by the catalogue, study causal graph construction. The calibration assumptions here are modelling choices. The optimization uses standard fractional knapsack reasoning.

The Lean file contains the statement. The mathematical argument awaits independent review. Catalogue credit belongs to Boundless Research, CA-OP-LLM-2. See the repository LICENSE and NOTICE.
