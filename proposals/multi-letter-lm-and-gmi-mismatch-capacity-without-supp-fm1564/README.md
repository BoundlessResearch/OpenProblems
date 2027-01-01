# Multi-Letter LM and GMI Mismatch Capacity Without Support Positivity or Boundedness

## Question

Let $W(y \mid x)$ be a finite-alphabet discrete memoryless channel (DMC) on $\mathcal{X} \times \mathcal{Y}$ paired with a non-negative decoding metric $q : \mathcal{X} \times \mathcal{Y} \to [0, \infty)$ extended to blocklength $n$ via the product metric $q^{n}(x^{n}, y^{n}) = \prod_{i=1}^{n} q(x_{i}, y_{i})$. The mismatch capacity $C_{q}^{\mathrm{mm}}(W)$ is the supremum of all rates achievable with vanishing maximal (or average) error probability under a maximum-metric decoder $\hat{m}(y^{n}) = \arg\max_{m} q^{n}(x^{n}(m), y^{n})$. Two fundamental multi-letter lower bounds are the $n$-letter generalized mutual information $C_{\mathrm{GMI}}^{(n)}$ and the $n$-letter LM rate $C_{\mathrm{LM}}^{(n)}$, satisfying $C_{\mathrm{GMI}}^{(n)} \le C_{\mathrm{LM}}^{(n)} \le C_{q}^{\mathrm{mm}}(W)$ for every $n \ge 1$.

In `arXiv:2612.27539v1`, Molina, Moeini, and Guillen i Fabregas introduce a mismatched Verdu-Han lower bound (Theorem 1) using the tilted mismatched information density
$$\imath_{q_{s_{n}}^{n}}(x^{n}, y^{n}) = \log \frac{q^{n}(x^{n}, y^{n})^{s_{n}}}{\sum_{\bar{x}^{n}} P_{X^{n}}(\bar{x}^{n}) q^{n}(\bar{x}^{n}, y^{n})^{s_{n}}}$$
with a coupling factor $f_{n} \le 2$ (Corollary 1.2). Using this bound, Theorem 2 proves the general information-spectrum mismatch capacity formula
$$C_{\boldsymbol{q}}^{\mathrm{mm}}(\boldsymbol{W}) = \sup_{\boldsymbol{P}_{\boldsymbol{X}}} \sup_{\boldsymbol{s}} \underline{I}_{\boldsymbol{q}^{\boldsymbol{s}}}(\boldsymbol{X}; \boldsymbol{Y})$$
for non-negative **bounded** metrics (in contrast to Somekh-Baruch's general formula (19), which also covers metrics taking value $+\infty$). Furthermore, Theorem 3 and Proposition 3.1 resolve the Csiszar-Narayan conjecture
$$C_{q}^{\mathrm{mm}}(W) = \lim_{n \to \infty} C_{\mathrm{LM}}^{(n)} = \lim_{n \to \infty} C_{\mathrm{GMI}}^{(n)}$$
for finite-alphabet DMCs with product metrics satisfying **both** boundedness and the strict support-positivity condition
$$\min_{(x, y) : W(y \mid x) > 0} q(x, y) > 0 \qquad \text{(eq. (79))}.$$
In Appendix A, eq. (79) is used critically to ensure uniform integrability of the normalized tilted mismatched information density sequence $Z_{n}$, yielding $\mathrm{p}\text{-}\liminf Z_{n} \le \liminf \mathbb{E}[Z_{n}]$ and hence matching the information-spectrum converse with the multi-letter GMI/LM achievability limit.

**Original Open Problem**:
1. **Multi-Letter LM/GMI Characterization Without Support Positivity**: Suppose $W$ is a finite-alphabet DMC and $q : \mathcal{X} \times \mathcal{Y} \to [0, \infty)$ is a non-negative bounded product metric that violates eq. (79), i.e., there exists at least one pair $(x, y) \in \mathcal{X} \times \mathcal{Y}$ with $W(y \mid x) > 0$ and $q(x, y) = 0$. In this regime, uniform integrability of the tilted mismatched information density fails and zero-metric transitions can induce combinatorial zero-error confusability obstructions. Prove that the multi-letter identities $C_{q}^{\mathrm{mm}}(W) = \lim_{n \to \infty} C_{\mathrm{LM}}^{(n)}$ and $C_{q}^{\mathrm{mm}}(W) = \lim_{n \to \infty} C_{\mathrm{GMI}}^{(n)}$ still hold for every finite-alphabet DMC and bounded non-negative product metric without support positivity, or construct an explicit finite-alphabet DMC $(W, q)$ with $q(x, y) = 0$ on some $W(y \mid x) > 0$ exhibiting a strict gap $\lim_{n \to \infty} C_{\mathrm{LM}}^{(n)} < C_{q}^{\mathrm{mm}}(W)$.
2. **Extension to Extended-Real Metrics ($q(x, y) \in [0, \infty]$)**: Determine whether the tilted information-spectrum formula of Theorem 2 and the multi-letter LM/GMI limit of Theorem 3 extend to extended-real product metrics $q : \mathcal{X} \times \mathcal{Y} \to [0, \infty]$ on finite alphabets (capturing hard decoding constraints alongside zero-metric transitions), or characterize the exact structural condition on the zero- and infinity-support sets of $q$ necessary and sufficient for $\lim_{n \to \infty} C_{\mathrm{LM}}^{(n)} = C_{q}^{\mathrm{mm}}(W)$.

**Honest Prose Fallback Rationale (`lean = no`)**:
Mathlib v4.36.0 lacks formal information-spectrum probability-liminf calculus, mismatched random-coding error exponents, multi-letter LM/GMI capacity sequences, and zero-error graph confusability coupling needed to formalize this information-theoretic open problem faithfully without stubs.

## Known

Let $W(y \mid x)$ be a finite-alphabet discrete memoryless channel (DMC) on $\mathcal{X} \times \mathcal{Y}$ paired with a non-negative decoding metric $q : \mathcal{X} \times \mathcal{Y} \to [0, \infty)$ extended to blocklength $n$ via the product metric $q^{n}(x^{n}, y^{n}) = \prod_{i=1}^{n} q(x_{i}, y_{i})$. The mismatch capacity $C_{q}^{\mathrm{mm}}(W)$ is the supremum of all rates achievable with vanishing maximal (or average) error probability under a maximum-metric decoder $\hat{m}(y^{n}) = \arg\max_{m} q^{n}(x^{n}(m), y^{n})$. Two fundamental multi-letter lower bounds are the $n$-letter generalized mutual information $C_{\mathrm{GMI}}^{(n)}$ and the $n$-letter LM rate $C_{\mathrm{LM}}^{(n)}$, satisfying $C_{\mathrm{GMI}}^{(n)} \le C_{\mathrm{LM}}^{(n)} \le C_{q}^{\mathrm{mm}}(W)$ for every $n \ge 1$.

In `arXiv:2612.27539v1`, Molina, Moeini, and Guillen i Fabregas introduce a mismatched Verdu-Han lower bound (Theorem 1) using the tilted mismatched information density
$$\imath_{q_{s_{n}}^{n}}(x^{n}, y^{n}) = \log \frac{q^{n}(x^{n}, y^{n})^{s_{n}}}{\sum_{\bar{x}^{n}} P_{X^{n}}(\bar{x}^{n}) q^{n}(\bar{x}^{n}, y^{n})^{s_{n}}}$$
with a coupling factor $f_{n} \le 2$ (Corollary 1.2). Using this bound, Theorem 2 proves the general information-spectrum mismatch capacity formula
$$C_{\boldsymbol{q}}^{\mathrm{mm}}(\boldsymbol{W}) = \sup_{\boldsymbol{P}_{\boldsymbol{X}}} \sup_{\boldsymbol{s}} \underline{I}_{\boldsymbol{q}^{\boldsymbol{s}}}(\boldsymbol{X}; \boldsymbol{Y})$$
for non-negative **bounded** metrics (in contrast to Somekh-Baruch's general formula (19), which also covers metrics taking value $+\infty$). Furthermore, Theorem 3 and Proposition 3.1 resolve the Csiszar-Narayan conjecture
$$C_{q}^{\mathrm{mm}}(W) = \lim_{n \to \infty} C_{\mathrm{LM}}^{(n)} = \lim_{n \to \infty} C_{\mathrm{GMI}}^{(n)}$$
for finite-alphabet DMCs with product metrics satisfying **both** boundedness and the strict support-positivity condition
$$\min_{(x, y) : W(y \mid x) > 0} q(x, y) > 0 \qquad \text{(eq. (79))}.$$
In Appendix A, eq. (79) is used critically to ensure uniform integrability of the normalized tilted mismatched information density sequence $Z_{n}$, yielding $\mathrm{p}\text{-}\liminf Z_{n} \le \liminf \mathbb{E}[Z_{n}]$ and hence matching the information-spectrum converse with the multi-letter GMI/LM achievability limit.

**Original Open Problem**:
1. **Multi-Letter LM/GMI Characterization Without Support Positivity**: Suppose $W$ is a finite-alphabet DMC and $q : \mathcal{X} \times \mathcal{Y} \to [0, \infty)$ is a non-negative bounded product metric that violates eq. (79), i.e., there exists at least one pair $(x, y) \in \mathcal{X} \times \mathcal{Y}$ with $W(y \mid x) > 0$ and $q(x, y) = 0$. In this regime, uniform integrability of the tilted mismatched information density fails and zero-metric transitions can induce combinatorial zero-error confusability obstructions. Prove that the multi-letter identities $C_{q}^{\mathrm{mm}}(W) = \lim_{n \to \infty} C_{\mathrm{LM}}^{(n)}$ and $C_{q}^{\mathrm{mm}}(W) = \lim_{n \to \infty} C_{\mathrm{GMI}}^{(n)}$ still hold for every finite-alphabet DMC and bounded non-negative product metric without support positivity, or construct an explicit finite-alphabet DMC $(W, q)$ with $q(x, y) = 0$ on some $W(y \mid x) > 0$ exhibiting a strict gap $\lim_{n \to \infty} C_{\mathrm{LM}}^{(n)} < C_{q}^{\mathrm{mm}}(W)$.
2. **Extension to Extended-Real Metrics ($q(x, y) \in [0, \infty]$)**: Determine whether the tilted information-spectrum formula of Theorem 2 and the multi-letter LM/GMI limit of Theorem 3 extend to extended-real product metrics $q : \mathcal{X} \times \mathcal{Y} \to [0, \infty]$ on finite alphabets (capturing hard decoding constraints alongside zero-metric transitions), or characterize the exact structural condition on the zero- and infinity-support sets of $q$ necessary and sufficient for $\lim_{n \to \infty} C_{\mathrm{LM}}^{(n)} = C_{q}^{\mathrm{mm}}(W)$.

**Honest Prose Fallback Rationale (`lean = no`)**:
Mathlib v4.36.0 lacks formal information-spectrum probability-liminf calculus, mismatched random-coding error exponents, multi-letter LM/GMI capacity sequences, and zero-error graph confusability coupling needed to formalize this information-theoretic open problem faithfully without stubs.

## Sources

- [Mismatch Capacity Revisited: General Formula and the Csiszár-Narayan Conjecture (arXiv:2612.27539)](https://arxiv.org/abs/2612.27539)
