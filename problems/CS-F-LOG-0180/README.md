# Existence of a Radius-3 One-Dimensional Binary Circular Cellular Automaton Rule Solving the Parity Problem

## Question

Consider a one-dimensional, binary, circular cellular automaton (CA) with local transition rule $f : \{0, 1\}^{2r + 1} \to \{0, 1\}$ of radius $r$ acting synchronously on periodic rings $\{0, 1\}^n$ via
$$F(x)_i = f(x_{i - r \bmod n}, \dots, x_i, \dots, x_{i + r \bmod n}).$$
A local rule $f$ is *perfect* (solves the *parity problem*) if for every odd ring size $n \ge 1$ and every initial configuration $x \in \{0, 1\}^n$, there exists a finite step $T$ such that $F^t(x)$ equals the all-$1$ configuration for all $t \ge T$ if the Hamming weight of $x$ is odd, and equals the all-$0$ configuration for all $t \ge T$ if the Hamming weight of $x$ is even. (No rule can solve the problem on even-sized rings, since $f(1^{2r+1}) = 1$ would fail on $x = 1^n$ of even weight.)

Does there exist a radius-$3$ local rule $f : \{0, 1\}^7 \to \{0, 1\}$ (7-cell neighborhood) that solves the parity problem on every odd-sized circular lattice?

## Known

Heather Betel, Pedro P. B. de Oliveira, and Paola Flocchini (*On the Parity Problem in One-Dimensional Cellular Automata*, `arXiv:1208.2758`, August 2012) proved that no radius-$2$ rule solves the parity problem even when restricted to prime-sized rings, and constructed the radius-$4$ (9-cell neighborhood) `BFO` rule, leaving radius $3$ open:

> *"Whether or not there exists a radius 3 rule that solves the parity problem remains an open problem."*

In Section 1 they note empirical search evidence against a perfect radius-$3$ rule, alongside the possibility of radius-$3$ rules succeeding on prime-sized lattices.

A size-13 counterexample (`0001110101001`) to the original radius-$4$ `BFO` rule was later identified in 2016 (prompting an unproved `BFOm` modification). Subsequently, Barbara Wolnik, Anna Nenca, Pedro Paulo Balbi, and Bernard De Baets (*Cellular automata can really solve the parity problem*, `arXiv:2501.08684`, 2025) gave a complete proof for a corrected radius-$4$ rule, confirming that a single synchronous radius-$4$ rule solves the parity problem for all odd-sized rings $X_{\text{odd}} = \bigcup_{m \ge 0} \{0, 1\}^{2m+1}$. Thus the minimal radius is known to lie in $\{3, 4\}$, and the existence of a synchronous radius-$3$ rule remains open.

## Lean statement

Formalized cleanly in [`TC1103.lean`](../../Boundless/Problems/Curated/TC1103.lean) as [`DriveCurated.Batch211.TC1103.Radius3CAParityProblem`](../../Boundless/Problems/Curated/TC1103.lean), ported from `Batch211/Domain6_TheoryCS.lean`. Uses `Radius3CARule`, periodic wrap-around `stepCA3`, iteration `iterCA3`, global parity `configParity`, and `convergesToUniform` over odd rings $n = 2m + 3$. Two proved sanity theorems (`tc1103_sample_parity` via `decide`, and `uniform_three_forces_homogeneous_fixed` together with `homogeneous_fixed_solves_one`) verify sample parity and show that uniform convergence for $n = 3$ forces $f(0^7) = 0$ and $f(1^7) = 1$, whence the $n = 1$ case follows automatically.

## Sources

- [On the Parity Problem in One-Dimensional Cellular Automata (Betel, de Oliveira, and Flocchini, 2012)](https://arxiv.org/abs/1208.2758)
- [Cellular automata can really solve the parity problem (Wolnik, Nenca, Balbi, and De Baets, 2025)](https://arxiv.org/abs/2501.08684)
