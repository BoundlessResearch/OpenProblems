# Reversal State Complexity Upper Bound for Binary DFAOs

## Question

Let $f : \Sigma^* \to \Delta$ be computed by a minimal $n$-state deterministic finite automaton with output (DFAO) over a binary input alphabet $|\Sigma| = 2$ and an output alphabet $\Delta$ of size $k \ge 3$ (with $k < n$, surjective output map). Can the reversal $f^R(w) = f(w^R)$ ever achieve the general upper bound $k^n$ on state complexity?

Davies (2017) conjectures that $k^n$ is never reachable over a binary input alphabet when $k \ge 3$ (whereas it is reachable for all $n$ when $k = 2$, and for all $k, n$ when $|\Sigma| \ge 3$).

## Known

- For any $n$-state DFAO with $|\Delta| = k$, the reversal $f^R$ has state complexity at most $k^n$, and this bound is tight for $|\Sigma| \ge 3$ (and for $|\Sigma| = 2, k = 2$).
- The state complexity of $f^R$ is determined entirely by the transition monoid $M \subseteq Q^Q$ of a trim DFAO computing $f$ together with its output map $\tau : Q \to \Delta$, namely $|\{\tau \circ g : g \in M\}|$.
- When $k = n \ge 3$, $k^n = n^n$ is already unreachable over a binary alphabet because the full transformation monoid $T_n$ cannot be $2$-generated for $n \ge 3$.
- For $3 \le k < n$, Davies (2017) establishes a lower bound $\max\{k^n - F(k, \ell, m) + G(k, \ell, m) : 1 < \ell < m, \ell + m = n, \gcd(\ell, m) = 1\}$ using $U_{\ell,m}$ transition monoids and verifies computationally that $k^n$ is unreachable for $(k, n) \in \{(3,4), (3,5), (3,6), (4,5)\}$.

In the primary source ([arXiv:1705.07150](https://arxiv.org/abs/1705.07150)), the authors state verbatim: "We conjecture it cannot be reached with a binary input alphabet except when $k = 2$, and give a lower bound for the case $3 \le k < n$."

## Sources

- Sylvie Davies (2017), *State Complexity of Reversals of Deterministic Finite Automata with Output* ([arXiv:1705.07150v2](https://arxiv.org/abs/1705.07150)), Abstract and Section 5, Open Problem 1.
