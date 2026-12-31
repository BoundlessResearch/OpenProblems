# Equational Equivalence of Kleene Lattices and Star-Continuous Kleene Lattices

## Question

Do Kleene lattices ($\mathsf{KL}$) and star-continuous Kleene lattices ($\mathsf{KL}^*$) share the same equational theory? That is, if an identity $s = t$ of Kleene lattice terms (built from variables, $0$, $1$, join $+$, meet $\cap$, sequential composition $\cdot$, and Kleene star $(\cdot)^*$) holds in every star-continuous Kleene lattice (where $x y^* z = \sup_{n \ge 0} x y^n z$ under the natural lattice order $a \le b \iff a + b = b$), must $s = t$ hold in every Kleene lattice?

## Known

- **Kleene algebras ($\mathsf{KA}$ vs $\mathsf{KA}^*$):** By Kozen (1994) and Krob (1991), finitary Kleene algebra $\mathsf{KA}$ and star-continuous Kleene algebra $\mathsf{KA}^*$ generate the **same** equational theory (complete for regular languages, $\mathrm{PSPACE}$-complete).
- **Action lattices ($\mathsf{AL}$ vs $\mathsf{AL}^*$):** When left and right residuals $(\backslash, /)$ are added alongside meets to form action lattices ($\mathsf{AL}$), Buszkowski (2007) and Palka (2007) proved that the equational theory of $\mathsf{AL}^*$ is $\Pi^0_1$-complete, whereas any recursively axiomatized equational theory like $\mathsf{AL}$ is at most $\Sigma^0_1$; hence $\mathsf{AL} \neq \mathsf{AL}^*$. Kuznetsov (LICS 2019 / `arXiv:1912.11273`, ACM TOCL 2021) proved that action logic ($\mathsf{AL}$) itself is undecidable ($\Sigma^0_1$-complete), and Kuznetsov–Pshenitsyn–Speranski (`arXiv:2408.02118`, *J. Symbolic Logic*, 2025) pinpointed the hyperarithmetical complexity of reasoning from hypotheses in $*$-continuous action lattices.
- **Kleene lattices ($\mathsf{KL}$ vs $\mathsf{KL}^*$, without residuals):** A Kleene lattice is a Kleene algebra equipped with a lattice meet operation $\cap$ (satisfying absorption with $+$, without requiring distributivity between $+$ and $\cap$). Buszkowski's $\Pi^0_1$-hardness reduction relies on residuals and does not apply to Kleene lattices without residuals. As Das and Pous state verbatim in CSL 2018 (Section 1, p. 19:3): *"This matter remains open for Kleene lattices since Buszkowski's lower bound does not apply."* Both whether $\mathsf{KL} = \mathsf{KL}^*$ and whether the equational theory of $\mathsf{KL}$ (or $\mathsf{KL}^*$) is decidable remain open (note also that the concrete language/relation variants $\mathsf{LKL}$ and $\mathsf{RKL}$ differ semantically from abstract $\mathsf{KL}$, and Das–De–Kuznetsov FSCD 2026 / `arXiv:2512.19401` studied semirings with fixed points $\mu$ rather than Kleene lattices vs $\mathsf{KL}^*$).

## Sources

- Anupam Das and Damien Pous, *"Non-Wellfounded Proof Theory For (Kleene+Action)(Algebras+Lattices)"*, 27th EACSL Annual Conference on Computer Science Logic (CSL 2018), LIPIcs Vol. 119, pp. 19:1–19:18 (`10.4230/LIPIcs.CSL.2018.19`), Section 1 (p. 19:3) and Section 2 (pp. 19:4–19:5). Long version: `hal-01703942`.
