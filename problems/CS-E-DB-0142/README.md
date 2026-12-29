# Polynomial Head-Disjunct Bound for the Bounded Linearization Lemma of Disjunctive Existential Rules

## Question

A *disjunctive existential rule* (dexr) over a finite relational schema $\mathbf{S}$ is a constant-free first-order sentence $\forall \bar{x}\,\forall \bar{y}\,(\phi(\bar{x},\bar{y}) \to \bigvee_{i=1}^k \exists \bar{z}_i\,\psi_i(\bar{x}_i,\bar{z}_i))$, interpreted over arbitrary (finite or infinite) relational $\mathbf{S}$-structures. It is an $(n,m,\ell)$-dexr if it mentions at most $n$ universally quantified variables in its body $\phi$, at most $m$ existentially quantified variables in each head disjunct $\psi_i$, and at most $\ell$ disjuncts in its head ($n + m > 0$, $\ell > 0$), and it is *linear* if its body contains at most one atom.

In the rewriting problem $\mathsf{G\text{-}to\text{-}L}$ (deciding whether a finite set $\Sigma$ of guarded dexrs is logically equivalent to some finite set of linear dexrs), Calautti, Console, and Pieris established a Bounded Linearization Lemma showing that if $\Sigma$ (consisting of $(n,m,\ell)$-dexrs) is finitely axiomatizable by linear dexrs, then it is finitely axiomatizable by linear $(n,m,\ell')$-dexrs for an explicit exponential bound $\ell'$ depending on $m, \ell, |\mathbf{S}|$, and the maximum arity $\operatorname{ar}(\mathbf{S})$.

**Open Problem (`arXiv:2508.11946v1`, Section 6.2):** Can a stronger version of the Bounded Linearization Lemma be established that provides a polynomial bound on the number $\ell'$ of head-disjuncts?

## Known

- Calautti, Console, and Pieris (`arXiv:2508.11946v1`, KR 2025) characterized finite axiomatizability by $(n,m,\ell)$-dexrs, linear $(n,m,\ell)$-dexrs, and guarded $(n,m,\ell)$-dexrs via criticality, closure under repairable direct products, and diagrammatic compatibility.
- Using linear-diagrammatic compatibility and a tree-elimination argument, their Bounded Linearization Lemma yields a bound $\ell'$ that is exponential in the arity/signature parameters, placing the $\mathsf{G\text{-}to\text{-}L}$ linear-rewritability decision problem in $\mathsf{3ExpTime}$.
- As the authors note immediately after posing the problem, a polynomial bound on $\ell'$ would improve their decision procedure for $\mathsf{G\text{-}to\text{-}L}$ to $\mathsf{2ExpTime}$, matching the optimal lower bound ("which is the best that we can hope for").

## Sources

- Marco Calautti, Marco Console, and Andreas Pieris, "Finite Axiomatizability by Disjunctive Existential Rules", [arXiv:2508.11946v1](https://arxiv.org/abs/2508.11946), Aug 2025 (KR 2025, pp. 196–205), Section 5 and Section 6.2 (`rewritability.tex`).
