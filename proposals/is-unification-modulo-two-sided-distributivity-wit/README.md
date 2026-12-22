# Is unification modulo two-sided distributivity with a multiplicative unit, $D_{f,g}\cup U_f$, decidable?

## Question

Let $D_{f,g}$ be the equational theory $f(x,g(y,z))\approx g(f(x,y),f(x,z))$, $f(g(y,z),x)\approx g(f(y,x),f(z,x))$ (both-sided distributivity of the binary symbol $f$ over the binary symbol $g$) and $U_f=\{f(x,e)\approx x,\ f(e,x)\approx x\}$. A $(D_{f,g}\cup U_f)$-unification problem is a finite system of equations $s_1\stackrel{?}{=}t_1,\dots,s_m\stackrel{?}{=}t_m$ between terms over $f,g,e$, variables and free constants; it is solvable if some substitution $\sigma$ makes $\sigma(s_i)=_{D_{f,g}\cup U_f}\sigma(t_i)$ for all $i$. Is solvability of $(D_{f,g}\cup U_f)$-unification problems decidable?

## Known

Baader and Snyder (Unification Theory, Handbook of Automated Reasoning, 2001, ch. 8, p. 478) survey distributivity: $D^l_{f,g}$-unification with constants is decidable in polynomial time (originally claimed by Tidén and Arnborg 1987; Marshall, Meadows, and Narendran, *LMCS* 11(2:11), 2015, `arXiv:1503.06687`, showed that Tidén and Arnborg's algorithm can produce exponentially large mgus and gave a corrected polynomial-time decision algorithm for one-sided distributivity); adding a unit makes the one-sided problem much harder (associative unification reduces to it), and decidability of $(D^l_{f,g}\cup U_f)$-unification with constants was shown by Schmidt-Schauß ("Decidability of unification in the theory of one-sided distributivity and a multiplicative unit", J. Symbolic Computation 22(3), 1996), extending to general unification by Baader–Schulz combination. Decidability of $D_{f,g}$-unification with constants (two-sided, no unit) was shown by Schmidt-Schauß ("An algorithm for distributive unification", RTA-96), with NP-hardness the best lower bound; $(D_{f,g}\cup A_g)$-unification with constants is undecidable (Szabó 1982, Siekmann–Szabó 1989). The chapter then states: "Decidability of $(D_{f,g}\cup U_f)$-unification is still an open problem." The sentence does not say which kind of unification problem (elementary, with constants or general) is meant; the question above uses unification with constants. No later source restating or resolving the question was found (arXiv and web searches, December 2026), so its open status rests on the 2001 survey. Related site entries on other equational theories: CS-F-LOG-0079, CS-F-LOG-0085, CS-F-LOG-0081, CS-D-LANG-0053.

## Sources

- [Unification Theory (Handbook of Automated Reasoning, Chapter 8)](https://www.cs.bu.edu/fac/snyder/publications/UnifChapter.pdf)
