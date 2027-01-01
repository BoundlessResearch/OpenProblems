# Triviality of Separable Affine n-Space Forms and Zariski Local Triviality of Etale-Locally Trivial A^n-Forms for n > 2

## Question

1. **Triviality of Separable $\mathbb{A}^{n}$-Forms over Fields ($n > 2$)**: For every integer $n \ge 3$ and every field $k$, determine whether every separable $\mathbb{A}^{n}$-form $V$ over $\operatorname{Spec} k$ (i.e., $V \times_{\operatorname{Spec} k} \operatorname{Spec} L \cong \mathbb{A}_{L}^{n}$ for a separable extension $L/k$) is necessarily trivial ($V \cong \mathbb{A}_{k}^{n}$), or construct a field $k$ and integer $n \ge 3$ possessing a nontrivial separable $\mathbb{A}^{n}$-form.
2. **Etale vs. Zariski Local Triviality over Normal Schemes ($n > 2$)**: Over an integral one-dimensional locally Noetherian normal scheme $X$ (such as $\operatorname{Spec} R$ for a Dedekind domain $R$), determine whether every etale-locally trivial $\mathbb{A}^{n}$-form ($n \ge 3$) over $X$ is Zariski-locally trivial (extending Theorem 1.3 from $n = 2$ to $n > 2$).

## Known

Let $k$ be a field and $X$ a $k$-scheme. An $X$-scheme $V \to X$ is an **etale-locally trivial $\mathbb{A}^{n}$-form** over $X$ if there exists an etale covering $\{U_{i} \to X\}$ such that $V \times_{X} U_{i} \cong \mathbb{A}_{U_{i}}^{n}$ for every $i$, corresponding to an etale-locally trivial $\operatorname{Aut}_{X}(\mathbb{A}_{X}^{n})$-torsor on $X_{\mathrm{et}}$. An $X$-scheme $V$ is a **separable $\mathbb{A}^{n}$-form** over $X$ if there exists a separable field extension $L/k$ such that $V \times_{\operatorname{Spec} k} \operatorname{Spec} L \cong \mathbb{A}_{X_{L}}^{n}$; by fpqc descent and finite presentation, every separable $\mathbb{A}^{n}$-form over $X$ is an etale-locally trivial $\mathbb{A}^{n}$-form.

In low dimensions, complete triviality and descent results are known:
- For $n = 1$, every separable $\mathbb{A}^{1}$-form over a field is trivial, and Dutta (2000) proved that every separable $\mathbb{A}^{1}$-form over $\operatorname{Spec} R$ is a rank-one vector bundle (hence Zariski-locally trivial).
- For $n = 2$, Kambayashi (1975) proved that every separable $\mathbb{A}^{2}$-form over a field $k$ is trivial ($V \cong \mathbb{A}_{k}^{2}$). Over Dedekind domains containing a field, Ghosh and Gupta (2025, Theorem 2.9) removed Dutta's characteristic-zero restriction by proving a DVR triviality criterion for $\mathbb{A}^{2}$-fibrations (Theorem 1.1). In `arXiv:2612.16658v1`, Ghosh extends this via Lemma 2.4 to prove Theorem 1.3 / Theorem 2.5: every etale-locally trivial $\mathbb{A}^{2}$-form over an integral one-dimensional locally Noetherian normal scheme $X$ is Zariski-locally trivial.

For $n \ge 3$, $\operatorname{Aut}(\mathbb{A}^{n})$ is not an algebraic group of finite type and lacks the amalgamated-product structure of $\operatorname{Aut}(\mathbb{A}^{2})$ used in Kambayashi's theorem and Sathaye's degree-reduction argument. Consequently, even over a field $k$, whether arbitrary separable $\mathbb{A}^{n}$-forms are trivial remains wide open.

Primary source open-problem quote: > "For $n > 2$, the triviality of arbitrary separable $\mathbb{A}^{n}$-forms remains open."

## Sources

- [A short exposition on $\mathbb{A}^2$-fibrations and locally trivial $\mathbb{A}^2$-forms (arXiv:2612.16658)](https://arxiv.org/abs/2612.16658)
