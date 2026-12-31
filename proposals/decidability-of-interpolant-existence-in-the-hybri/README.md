# Decidability of Interpolant Existence in the Hybrid μ-Calculus

## Question

Let $\mathcal{H}^\mu$ denote the hybrid $\mu$-calculus: multi-modal hybrid logic $\mathcal{H}$ (propositional letters, nominals interpreted as singleton sets, Boolean connectives, and diamond/box modalities $\langle R \rangle$, without the satisfaction operator $@$) extended with least and greatest fixed-point operators $\mu X.\,\varphi$ and $\nu X.\,\varphi$ (with bound fixed-point variables occurring positively). Given closed well-formed formulas $\varphi, \psi \in \mathcal{H}^\mu$, a Craig interpolant is a closed formula $\chi \in \mathcal{H}^\mu$ using only proposition letters, nominals, and relation symbols common to both $\varphi$ and $\psi$ such that $\models \varphi \to \chi$ and $\models \chi \to \psi$.

**Open Problem (`arXiv:2602.15821v3`, Section 7):** Is the interpolant existence problem decidable in the hybrid $\mu$-calculus $\mathcal{H}^\mu$ — i.e., given $(\varphi, \psi)$, can an algorithm decide whether a Craig interpolant $\chi \in \mathcal{H}^\mu$ exists for $\varphi \to \psi$ — and if so, how can interpolants be computed?

## Known

From the source abstract (arXiv:2602.15821):

> "Recent research has established complexity results for the problem of deciding the existence of interpolants in logics lacking the Craig interpolation property (CIP)."


- The plain modal $\mu$-calculus (without nominals) enjoys the Craig Interpolation Property (CIP) and even uniform interpolation (D'Agostino and Hollenberg 1996).
- In contrast, adding nominals breaks CIP even without fixed points: Jung, Kołodziejski, and Wolter (`arXiv:2602.15821v3`, LICS 2026 / LMCS) cite $(i \land \langle R \rangle i) \to (j \to \langle R \rangle j)$ (written $(a \land \langle R \rangle a) \to (b \to \langle R \rangle b)$ in the paper) as a valid implication with no shared nominals that admits no interpolant in $\mathcal{H}$ or $\mathcal{H}^\mu$.
- Jung, Kołodziejski, and Wolter give decision procedures and tight size bounds for interpolant existence in hybrid modal logics $\mathcal{H}$ and extensions without fixed points (such as $\mathcal{H}(@)$ and guarded/difference extensions), while leaving decidability and computation of interpolants in the hybrid $\mu$-calculus $\mathcal{H}^\mu$ open.

## Sources

- Jean Christoph Jung, Jędrzej Kołodziejski, and Frank Wolter, "Computation and Size of Interpolants for Hybrid Modal Logics", [arXiv:2602.15821v3](https://arxiv.org/abs/2602.15821), Dec 2026 (LICS 2026 / submitted to LMCS), Section 2 and Section 7.
