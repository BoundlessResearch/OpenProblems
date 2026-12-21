# Does Resolution over Cutting Planes $\mathrm{Res(CP)}$ require superpolynomial-size refutations?

## Question

The $\mathrm{Res(CP)}$ proof system, introduced by Krajíček (1998), extends the Cutting Planes ($\mathrm{CP}$) system by allowing each proof line to be a finite disjunction of integer linear inequalities $\bigvee_j (a_j^\top x \ge b_j)$, with integer splitting, weakening, nonnegative linear combination inside a disjunctive context, and Gomory–Chvátal rounding. Is there an infinite family of unsatisfiable CNF formulas $F_m$ with $|F_m|\to\infty$ such that every DAG-like $\mathrm{Res(CP)}$ refutation of $F_m$ has superpolynomial size in $|F_m|$?

## Known

Cook, Coullard and Turán introduced $\mathrm{CP}$ (1987); exponential refutation lower bounds for general DAG-like $\mathrm{CP}$ have been known since Krajíček (1997) and Pudlák (1997) via feasible interpolation on clique-colouring formulas. For tree-like $\mathrm{Res(CP)}$ (Stabbing Planes), Gläser and Pfetsch (SODA 2024) proved subexponential lower bounds. Hirsch and Sluch (Further simulations between tropical and linear programming, arXiv:2611.24548v1, 2026) prove exponential lower bounds for several tropical/threshold systems and write in Section 1: “Exponential lower bounds have been known for it since [Kra97, Pud97], while this question remains open for its extension Res(CP) [Kra98] that deals with disjunctions of linear inequalities.” No superpolynomial lower bound for DAG-like $\mathrm{Res(CP)}$ is known as of December 2026. Distinct proof systems on the site: CS-F-CPLX-0192 (Frege), CS-F-CPLX-0202 (Stabbing Planes), CS-F-CPLX-0216 (CP binary vs unary), CS-F-CPLX-0245 (Resolution automatability), CS-F-CPLX-0203 (IPS). The Lean statement asks for the stronger stretched-exponential form $2^{\Omega(|F|^{1/k})}$; a quasi-polynomial lower bound would answer the source question but not the Lean Goal, and faithfulness assumes the formalised $\mathrm{Res(CP)}$ rules are refutation-complete.

## Sources

- [Further simulations between tropical and linear programming](https://arxiv.org/abs/2611.24548)
