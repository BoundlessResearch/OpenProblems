# Characterization of p-Adic Denseness of Quotient Sets of Values Attained by Integral Forms

## Question

For a subset $A \subseteq \mathbb{Z}$, the **quotient set** (or **ratio set**) of $A$ is defined by
$$R(A) := \left\{\frac{a}{b} : a, b \in A,\, b \neq 0\right\} \subseteq \mathbb{Q}.$$
Given an integral form (homogeneous polynomial) $F \in \mathbb{Z}[x_1, \dots, x_m]$ of degree $d \ge 2$ in $m \ge 2$ variables, let $A = \{F(\mathbf{x}) : \mathbf{x} \in \mathbb{Z}^m\} \setminus \{0\}$ denote the set of nonzero integer values attained by $F$, and write $R(F) := R(A)$.

**Open Problem:** For a general integral form $F \in \mathbb{Z}[x_1, \dots, x_m]$ of degree $d \ge 3$ and a prime $p$, characterize when the quotient set $R(F)$ is dense in the $p$-adic field $\mathbb{Q}_p$—and in particular, determine exact structural conditions on $F$ under which $R(F)$ is dense in $\mathbb{Q}_p$ for all sufficiently large primes $p$.

In *p-Adic quotient sets: diagonal forms* (`arXiv:2201.04372v1` / *Archiv der Mathematik* 119(5):461–470, 2022, Abstract, `diagonal-forms-v2.tex` L100), Deepa Antony, Rupam Barman, and Piotr Miska state: *"It is an open problem to study the denseness of $R(A)$ in the $p$-adic numbers when $A$ is the set of nonzero values attained by an integral form."* Immediately following: *"This problem has been answered for quadratic forms."* The open problem is reiterated in Section 1 (`diagonal-forms-v2.tex` L120) and in their July 2026 sequel with Stevan Gajović and Daniel Širola (`arXiv:2308.08907v5`, Abstract and Section 1).

## Known

From the source abstract (arXiv:2201.04372):

> "For a set of integers $A$, we consider $R(A)=\{a/b: a, b\in A, b\neq 0\}$."


- **Complete classification for nonsingular quadratic forms ($d = 2$):** Donnay, Garcia, and Rouse (*J. Number Theory* 201:23–39, 2019; `arXiv:1812.11200v2`; see also Miska, *Indag. Math.* 32:639–645, 2021, `arXiv:2011.05415`) completely classified nonsingular integral quadratic forms $Q$: for a binary quadratic form ($m = 2$), $R(Q)$ is dense in $\mathbb{Q}_p$ if and only if the discriminant of $Q$ is a nonzero square in $\mathbb{Q}_p$ (equivalently, $Q$ factors into two distinct linear forms over $\mathbb{Q}_p$), whereas for any nonsingular quadratic form in $m \ge 3$ variables, $R(Q)$ is always dense in $\mathbb{Q}_p$.
- **Cubic forms and diagonal forms of higher degree ($d \ge 3$):** Antony and Barman (*Arch. Math.* 118(2):143–149, 2022; `arXiv:2110.05420v2`) analyzed binary diagonal cubic forms $ax^3 + by^3$ and proved (Theorem 7) that $R(C)$ is dense in $\mathbb{Q}_p$ whenever $C$ is a non-degenerate, integral, primitive cubic form in more than $9$ variables. Extending this to higher degrees, Antony, Barman, and Miska (*Arch. Math.* 119(5):461–470, 2022; `arXiv:2201.04372v1`) studied binary diagonal forms $ax^n + by^n$ for all $n \ge 3$ as well as higher-variable diagonal forms of degree $n \ge 3$ satisfying $\gcd(n, p(p-1)) = 1$, and proved (Theorem 1.8) the general obstruction that if an integral form $F$ is anisotropic over $\mathbb{F}_p$, then $R(F)$ is not dense in $\mathbb{Q}_p$.
- **Algebro-geometric criteria, large-prime theorems, and singular counterexamples (2023–2026):** In *On $p$-adic denseness of quotients of values of integral forms* (accepted in *Mathematika*; `arXiv:2308.08907v5`, July 14, 2026), Antony, Barman, Gajović, and Širola treat integral forms via projective hypersurfaces $V_+(F)$ and the form order $o(F)$ (the minimal number of variables after linear change of coordinates). They establish:
  1. Sufficient local criteria via Hensel's lemma and Miska–Murru–Sanna (*J. Number Theory* 197:218–227, 2019): if $F$ has a simple linear factor over $\mathbb{Z}_p$ or a non-singular zero over $\mathbb{F}_p$, then $R(F)$ is dense in $\mathbb{Q}_p$; they also derive explicit congruence criteria for binary cubic and quartic forms.
  2. Large-prime density for non-singular forms: if $F$ is non-singular with $o(F) \ge 3$, then $R(F)$ is dense in $\mathbb{Q}_p$ for all sufficiently large primes $p > M$ (using Lewis–Schuur / Zahid bounds); explicitly, for non-degenerate quintic forms of order $o(F) \ge 6$, $R(F)$ is dense in $\mathbb{Q}_p$ for every prime $p > 101$ (Theorem 1.3, via Leep–Yeomans).
  3. Singular composite-degree obstructions: non-singularity is essential, as they construct singular forms of composite degree and arbitrarily large order $m + 1$ whose quotient sets fail to be dense in $\mathbb{Q}_p$ for infinitely many primes $p$, as well as forms whose quotient sets are dense in at least one $\mathbb{Q}_p$ but only finitely many primes.
- **Remaining open frontier:** A general characterization across all degrees $d \ge 3$ and all primes $p$—covering small primes $p$, diagonal forms when $\gcd(n, p(p-1)) > 1$, singular forms, and Conjecture 1.6 of `arXiv:2308.08907v5` (whether for every prime degree $q$ there exists $m(q)$ such that every integral form of order $m$ and degree $q$ has $R(F)$ dense in $\mathbb{Q}_p$ for all sufficiently large $p > M(F, m)$, known only for $q = 2, 3, 5$)—remains open.

## Sources

- Deepa Antony, Rupam Barman, and Piotr Miska (2022), *$p$-Adic quotient sets: diagonal forms*, Archiv der Mathematik 119(5):461–470, DOI `10.1007/s00013-022-01785-3` ([arXiv:2201.04372v1](https://arxiv.org/abs/2201.04372)), Abstract and Section 1.
- Deepa Antony, Rupam Barman, Stevan Gajović, and Daniel Širola (July 2026), *On $p$-adic denseness of quotients of values of integral forms*, Mathematika (accepted) ([arXiv:2308.08907v5](https://arxiv.org/abs/2308.08907)), Abstract, Section 1, and Conjecture 1.6.
- Deepa Antony and Rupam Barman (2022), *$p$-adic quotient sets: cubic forms*, Archiv der Mathematik 118(2):143–149 ([arXiv:2110.05420v2](https://arxiv.org/abs/2110.05420)).
- Christopher Donnay, Stephan Ramon Garcia, and Jeremy Rouse (2019), *$p$-adic quotient sets II: Quadratic forms*, Journal of Number Theory 201:23–39 ([arXiv:1812.11200v2](https://arxiv.org/abs/1812.11200)).
