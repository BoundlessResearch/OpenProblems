# Bourin's Conjecture A: is $\|AZB\|\le\sqrt2\,\|ZAB\|$ for monotone pairs $(A,B)$, normal $Z$ and every symmetric norm?

## Question

A pair $(A,B)$ of positive semidefinite $n\times n$ complex matrices is a monotone pair if $A=f(C)$ and $B=g(C)$ for some Hermitian $C$ and non-decreasing functions $f,g$; equivalently, $A=U\operatorname{diag}(a)U^*$ and $B=U\operatorname{diag}(b)U^*$ for one unitary $U$ and non-negative non-increasing vectors $a,b$. A symmetric norm is a norm $\|\cdot\|$ on $\mathbb M_n(\mathbb C)$ with $\|UXV\|=\|X\|$ for all unitaries $U,V$. Is it true that for every $n$, every monotone pair $(A,B)$ in $\mathbb M_n^+$, every normal $Z\in\mathbb M_n$ ($Z^*Z=ZZ^*$) and every symmetric norm, $\|AZB\|\le\sqrt2\,\|ZAB\|$?

## Known

This is Conjecture A of J.-C. Bourin's habilitation thesis (A Journey into Matrix Analysis, arXiv:2307.03064, §1.1): "Let $Z\in\mathbb M_n$ be a normal matrix. If $(A,B)$ is a monotone pair in $\mathbb M_n^+$, then, for all symmetric norms, $\|AZB\|\le\sqrt2\|ZAB\|$." It goes back to Bourin (Some inequalities for norms on matrices and operators, Linear Algebra Appl. 292 (1999)) and is restated in Remark 3.17 of Bourin and Lee (Matrix Triangle Inequalities: Past, Present, and Future, arXiv:2610.30538v1, October 2026): "If $(A,B)$ is a monotone pair in $\mathbb M_n^+$, it is natural to conjecture [Bou99] that, for every symmetric norm, $\|AZB\|\le\sqrt2\|ZAB\|$", directly after Theorem 3.7, the Hilbert–Schmidt case $\|AZB\|_2\le\|ZAB\|_2$ for normal $Z$ (reversed for antimonotone pairs), which is equivalent to the trace inequality $\operatorname{Tr}Z^*AZB\le \operatorname{Tr}Z^*ZAB$ (Corollary 3.8). The thesis also gives, for monotone pairs, $\|AEB\|_\infty \le\|EAB\|_\infty$ for projections $E$ and $\|ASB\|_\infty\le\sqrt2\|SAB\|_\infty$ for semi-unitary $S$ ($S^*S=SS^*$ a projection), and states that Conjecture A holds with the constant $8$ in place of $\sqrt2$ (E. Ricard, private communication). Normality of $Z$ cannot be dropped: for $A=B=\operatorname{diag}(1,\varepsilon)$ and $Z=E_{12}$, $AZB=\varepsilon E_{12}$ while $ZAB=\varepsilon^2E_{12}$, so no constant works for general $Z$. Related site entry: CS-F-SCI-0008 (Bourin's crossed-Heinz inequality, a different question). Neither the OpenAI release nor the Valency list claims it. arXiv searches (titles monotone pair; abstracts monotone pair with norm; author Bourin) and web searches in December 2026 found no resolution.

## Sources

- [A Journey into Matrix Analysis](https://arxiv.org/abs/2307.03064)
- [Matrix Triangle Inequalities: Past, Present, and Future](https://arxiv.org/abs/2610.30538)
