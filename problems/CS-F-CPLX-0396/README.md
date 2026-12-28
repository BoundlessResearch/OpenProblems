# Polynomial-Factor Hardness of Approximating 2-CSPs in Alphabet Size Times Variable Count

## Question

Consider a binary Constraint Satisfaction Problem (`2-CSP`) instance with variable set $V$ ($n = |V|$), alphabet $\Sigma$ ($q = |\Sigma|$), and binary constraints $(u, v, R_{uv})$ with $R_{uv} \subseteq \Sigma \times \Sigma$. The value of an instance is the maximum number (or fraction) of constraints simultaneously satisfied by an assignment $\sigma : V \to \Sigma$.

Is it $\mathsf{NP}$-hard to approximate `2-CSP` to within a polynomial factor of $|\Sigma| \cdot |V|$? That is, does there exist a constant integer $d \ge 1$ such that any polynomial-time algorithm computing an assignment achieving value within factor $O\bigl((|\Sigma|\,|V|)^{1/d}\bigr)$ of optimal implies $\mathsf{P} = \mathsf{NP}$?

## Known

This question is the arity $q = 2$ specialization of the **Sliding Scale Conjecture** of Bellare, Goldwasser, Lund, and Russell (1993; tracked in `CS-F-CPLX-0004`), which posits that there exists *some* constant arity $q = O(1)$ for which $q$-CSPs are $\mathsf{NP}$-hard to approximate within $(|\Sigma|\,|V|)^{\Omega(1)}$ (equivalently $n^{-c}$ for constant $c > 0$ when $|\Sigma| = \operatorname{poly}(n)$). As Dinur and Manurangsi observe, hardness for `2-CSP` within $(|\Sigma|\,|V|)^{\Omega(1)}$ is *"a special case of the so-called Sliding Scale Conjecture"*, since polynomial-factor hardness for $q = 2$ immediately implies the general constant-arity Sliding Scale Conjecture and further decouples $|\Sigma|$ from $|V|$ (whereas the converse reduction from $q$-CSP to $2$-CSP via projection games squares/blows up $|\Sigma|$ into $|\Sigma|^q$, breaking $(|\Sigma|\,|V|)^{\Omega(1)}$ scaling when $|\Sigma|$ is large).

In *ETH-Hardness of Approximating 2-CSPs and Directed Steiner Network* (`arXiv:1805.03867`, ITCS 2018), Irit Dinur and Pasin Manurangsi established that assuming the Exponential Time Hypothesis (ETH), no polynomial-time algorithm can approximate `2-CSP` within factor $|V|^{1 - o(1)}$ even when $|\Sigma|$ is superpolynomial in $|V|$, highlighting the gap between separating $|V|$ from $|\Sigma|$ under ETH versus establishing $(|\Sigma|\,|V|)^{\Omega(1)}$ hardness under $\mathsf{P} \neq \mathsf{NP}$: *"One such problem is whether it is hard to approximate 2-CSPs to within a polynomial factor of $|\Sigma| |V|$."* Both the `2-CSP` $(|\Sigma|\,|V|)^{\Omega(1)}$ hardness question and the general Sliding Scale Conjecture remain open.

## Lean statement

Re-formalized faithfully in `Statement.lean` as `DriveCurated.Batch209.TC1096.TwoCSPPolyFactorHardnessConjecture` (fixing the batch submission bug where the `WordRAM` program ignored constraints and ran independently of the arbitrary assignment oracle `alg`, collapsing the statement to `P = NP`). Inlines the standalone Turing-machine complexity prefix (`Language`, `P`, `NP`, `FP`) from `Boundless/Problems/Reserve/MachineModel.lean`, defines `TwoCSPConstraint`, `TwoCSPInstance`, `satisfiedCount`, canonical prefix-free encoder `encodeTwoCSP` (including full `alphabetSize × alphabetSize` constraint tables), total computable assignment decoder `decodeTwoCSPAssignment`, and `HasFPPolyFactorTwoCSPApprox`, together with four proved sanity theorems (`satisfiedCount_le_length`, `satisfiedCount_nil`, `encodeTwoCSP_length_ge`, and `splitUnaryNat_encodeNat`). Formalized for Lean 4 / Mathlib `v4.36.0`.

## Sources

- [ETH-Hardness of Approximating 2-CSPs and Directed Steiner Network (Dinur and Manurangsi, 2018)](https://arxiv.org/abs/1805.03867)
