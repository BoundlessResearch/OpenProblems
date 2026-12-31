# Asymptotic Stability of Moving Kinks with Internal Modes

## Question

Consider the $(1+1)$-dimensional nonlinear scalar field equation
$$
\partial_t^2 \phi - \partial_x^2 \phi + W'(\phi) = 0, \qquad (t, x) \in \mathbb{R} \times \mathbb{R},
$$
where $W \in C^\infty(\mathbb{R})$ is an even potential ($W(-u) = W(u)$) satisfying $W(\zeta) = W(-\zeta) = 0$ for some $\zeta > 0$, $\omega^2 := W''(\zeta) > 0$, and $W(h) > 0$ for all $h \in (-\zeta, \zeta)$. Such a potential admits a unique static odd kink solution $H(x)$ solving $-H'' + W'(H) = 0$ with $\lim_{x \to \pm\infty} H(x) = \pm\zeta$, and for every subluminal velocity $v \in (-1, 1)$ its Lorentz boost yields a moving kink $H(\gamma(x - vt))$ with $\gamma = (1 - v^2)^{-1/2}$.

For a fixed subluminal velocity $v_0 \in (-1, 1)$ and a general configuration of internal modes—discrete eigenvalues $\lambda_j^2 \in (0, \omega^2)$ ($j = 1, \dots, N$) of the linearized Schrödinger operator $L = -\partial_x^2 + W''(H)$—under what sufficient structural, transformed repulsivity, and nonlinear Fermi golden rule (FGR) conditions is the moving kink asymptotically stable locally in the energy space $H^1(\mathbb{R}) \times L^2(\mathbb{R})$? That is, for sufficiently small energy-space perturbations around $(H(\gamma_0(x - x_0)), -\gamma_0 v_0 H'(\gamma_0(x - x_0)))$, must there exist modulation parameters $(v(t), x(t))$ with $\lim_{t \to \infty} v(t) = v_\infty \in (-1, 1)$ and $x'(t) \to v_\infty$ such that the remainder converges locally in energy space to $(0, 0)$ (in the co-moving frame) as $t \to \infty$? In particular, the problem remains open when $L$ has multiple internal modes ($N \ge 2$), when an internal mode frequency requires higher-order FGR resonances, or when threshold resonances are present (as in the pure $\phi^4$ kink model).

## Known

From the source abstract (arXiv:2203.13468):

> "We give a sufficient condition, in the spirit of Kowalczyk-Martel-Munoz-Van Den Bosch \cite{KMMvdB21AnnPDE}, for the local asymptotic stability of kinks under odd perturbations."


- **Moving kinks without internal modes:** Kowalczyk, Martel, Muñoz, and Van Den Bosch (*Ann. PDE* 2021) gave an explicit transformed repulsivity criterion proving local energy-space asymptotic stability of both static and moving kinks under arbitrary small $H^1 \times L^2$ perturbations when $L$ has no internal modes and no threshold resonance (see also Komech and Kopylova, `arXiv:0910.5538`, for moving kinks under earlier spectral and decay hypotheses).
- **Static kinks with general internal modes under odd perturbations:** Cuccagna and Maeda (`arXiv:2203.13468`, *NoDEA* 2023) proved local asymptotic stability of static odd kinks ($v = 0$) under odd perturbations in the presence of quite general configurations of multiple internal modes, assuming a nonlinear Fermi golden rule and non-resonance at threshold for the twice-transformed operator $L_D$ (notably excluding the pure $\phi^4$ potential, where $L_D = -\partial_x^2 + \omega^2$ has a threshold resonance). They explicitly left the extension to moving kinks as an open problem.
- **Single internal mode for moving kinks (November 2026):** Chen, Li, and Yang (`arXiv:2611.13279`) established asymptotic stability of moving kinks near every fixed subluminal velocity in $H^1 \times L^2$ for scalar field equations with exactly one internal mode ($\sigma_p(L) = \{0, \lambda^2\}$, $\omega/2 < \lambda < \omega$, second-harmonic FGR) and no threshold resonance, using a velocity normal form, matrix Darboux transformations, and two-scale virial estimates (applied to double sine-Gordon and $\phi^4$ perturbations). Extending the moving-kink stability theorem to multiple internal modes ($N \ge 2$), generalized FGR resonances, or threshold-resonant settings remains open; Chen, Li, and Yang note an unpublished manuscript in preparation by Kowalczyk and Martel on moving kinks in the bag model.

## Sources

- Scipio Cuccagna and Masaya Maeda, "Asymptotic stability of kink with internal modes under odd perturbation," *Nonlinear Differential Equations and Applications (NoDEA)* 30 (2023), Paper No. 1, DOI: `10.1007/s00030-022-00806-y` ([arXiv:2203.13468](https://arxiv.org/abs/2203.13468)).
- Michał Kowalczyk, Yvan Martel, Claudio Muñoz, and Hanne Van Den Bosch, "A sufficient condition for asymptotic stability of kinks in general (1+1)-scalar field models," *Annals of PDE* 7 (2021), no. 1, Paper No. 10, 98 pp., DOI: `10.1007/s40818-021-00098-y` ([arXiv:2008.01276](https://arxiv.org/abs/2008.01276)).
- Gong Chen, Yongming Li, and Zhaojie Yang, "Asymptotic Stability of Moving Kinks with an Internal Mode," 2026 ([arXiv:2611.13279](https://arxiv.org/abs/2611.13279)).
