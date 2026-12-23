# Does the polylogarithmic-loss or weak Karchmer-Raz-Wigderson (KRW) composition conjecture hold for total Boolean functions?

## Question

For total non-constant Boolean functions $f : \{0,1\}^m \to \{0,1\}$ and $g : \{0,1\}^n \to \{0,1\}$, let $f \diamond g : (\{0,1\}^n)^m \to \{0,1\}$ denote their block composition
$$(f \diamond g)(x_1, \dots, x_m) = f(g(x_1), \dots, g(x_m)),$$
and let $D(h)$ denote the minimum depth of a fan-in-two De Morgan formula (over $\{\land, \lor\}$ with input literals at the leaves) computing $h$.

Following the December 2026 unconditional refutation of the tight additive and sub-logarithmic-loss forms of the Karchmer-Raz-Wigderson (KRW) conjecture (including the additive form $D(f \diamond g) \ge D(f) + D(g) - O(1)$ formalized in `CS-F-CPLX-0029`, and more generally every loss $c \log_2(mn) + C$ with $c < 1$), do the remaining open complexity-theoretic formulations that still suffice to prove $\mathsf{P} \not\subseteq \mathsf{NC}^1$ hold for total Boolean functions? Specifically:

1. **Polylogarithmic-loss KRW conjecture (total functions):** Do there exist constants $a \ge 2$ and $C > 0$ such that for all non-constant total Boolean functions $f : \{0,1\}^m \to \{0,1\}$ and $g : \{0,1\}^n \to \{0,1\}$,
   $$D(f \diamond g) \ge D(f) + D(g) - C \log_2^a(mn)?$$
2. **Weak (existential-inner) KRW conjecture (total functions):** Does there exist a constant $c > 0$ such that for every non-constant total Boolean function $f : \{0,1\}^m \to \{0,1\}$ and every $n \ge 2$, there exists a total Boolean function $g : \{0,1\}^n \to \{0,1\}$ satisfying
   $$D(f \diamond g) \ge D(f) + n - c \log_2(mn)?$$

Either statement (or a proof of either one's negation) settles the viability of the remaining open KRW program for separating $\mathsf{P}$ from $\mathsf{NC}^1$.

## Known

- **Origin and $\mathsf{P} \not\subseteq \mathsf{NC}^1$ implication (Karchmer, Raz, and Wigderson, 1995):** Karchmer, Raz, and Wigderson introduced the informal conjecture $D(f \diamond g) \approx D(f) + D(g)$ and showed that iterating composition yields super-logarithmic formula depth lower bounds for an explicit function in $\mathsf{P}$, thereby implying $\mathsf{P} \not\subseteq \mathsf{NC}^1$.
- **Universal-relation and restricted-inner milestones:**
  - Gavinsky, Meir, Weinstein, and Wigderson (STOC 2014; SIAM J. Comput. 2017) proved the KRW composition bound when the inner function is replaced by the universal relation using information complexity.
  - Dinur and Meir (CCC 2016; Computational Complexity 2018) established the KRW composition bound when the inner function is parity, recovering Håstad's $n^{3 - o(1)}$ De Morgan formula size lower bound through Karchmer-Wigderson communication games.
  - Mihajlin and Smal (CCC 2021) introduced the XOR-KRW relaxation and investigated compositions with multiplexer/XOR gadgets to bypass barriers toward $\mathsf{P} \not\subseteq \mathsf{NC}^1$.
- **December 2026 refutation of tight forms (`000152-tight-krw-conjecture-false`):** A Lean-verified construction in December 2026 unconditionally refuted the tight KRW conjecture for total Boolean functions whenever the additive loss is $c \log_2(mn) + C$ with $c < 1$ (which in particular refutes the additive statement `CS-F-CPLX-0029`, $D(f \diamond g) \ge D(f) + D(g) - c$). The same work showed that any $O(\log(mn))$ loss fails unconditionally for partial inner functions and implies a polynomial-hierarchy collapse ($\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$, $\mathsf{PH} = \Sigma_3^p$) for total inner functions, and that losses $c \log_2^a(mn)$ with $1 \le a < 2$ fail for partial inner functions while implying $2^{O(\log^a N)}$ nondeterministic circuits for $\mathsf{coNP}$ on total functions.
- **Why the polylogarithmic ($a \ge 2$) and weak forms remain open:** The December 2026 counterexample uses an inner function on $n = 2^m$ bits whose parallel homomorphic evaluation saves almost all of $D(f) \approx m = \log_2 n$, leaving losses of order $\Omega(\log^2(mn))$ completely untouched. Moreover, the weak KRW conjecture only requires the existence of *some* inner function $g$ (such as a random $g$) adding depth $n - O(\log(mn))$ under $f$, and the same Lean development proves formally (`KRW.OpenFormsSeparate`) that both the polylogarithmic-loss conjecture for any $a \in \mathbb{N}$ and the weak KRW conjecture still unconditionally imply $\mathsf{P} \not\subseteq \mathsf{NC}^1$. No resolution of either open form was found as of December 2026.

## Sources

- [Super-logarithmic depth lower bounds via the direct sum in communication complexity (Karchmer, Raz, and Wigderson, Computational Complexity 5(3-4), 191-204, 1995)](https://doi.org/10.1007/BF01206317)
- [Toward Better Formula Lower Bounds: An Information Complexity Approach to the KRW Composition Conjecture (Gavinsky, Meir, Weinstein, and Wigderson, STOC 2014)](https://doi.org/10.1145/2591796.2591856)
- [Toward Better Formula Lower Bounds: The Composition of a Function and a Universal Relation (Gavinsky, Meir, Weinstein, and Wigderson, SIAM J. Comput. 46(1), 114-131, 2017)](https://doi.org/10.1137/15M1018319)
- [Toward the KRW Composition Conjecture: Cubic Formula Lower Bounds via Communication Complexity (Dinur and Meir, Computational Complexity 27(3), 375-462, 2018)](https://doi.org/10.1007/s00037-017-0159-x)
- [Toward Better Depth Lower Bounds: The XOR-KRW Conjecture (Mihajlin and Smal, CCC 2021, LIPIcs Vol. 200, 38:1-38:24)](https://doi.org/10.4230/LIPIcs.CCC.2021.38)
- [Tight forms of the KRW conjecture are false (crypto-notes 000152, December 2026)](https://github.com/anthropics/crypto-notes/tree/main/notes/000152-tight-krw-conjecture-false)
