# Does single-pass streaming $(1/2+\varepsilon)$-approximation of Max-$k$-Monarchy require $\Omega(\sqrt{n})$ space?

## Question

Max-$k$-Monarchy is the Boolean Max-CSP whose predicate family is the $k$-Monarchy function $\mathrm{Mon}_k(x_1,\dots,x_k) = (x_2 \wedge \dots \wedge x_k) \vee (x_1 \wedge (x_2 \vee \dots \vee x_k))$ composed with all sign patterns. An $n$-variable instance is a stream of constraints, each a scope of $k$ variables with signs; its value is the maximum fraction of constraints satisfiable by a single assignment. A single-pass streaming algorithm reads $n$ and then the constraints once in order, keeping $s$ bits of memory, and outputs a value $v$; it $\alpha$-approximates the instance if $\alpha \cdot \mathrm{val} \le v \le \mathrm{val}$ with probability at least $2/3$. The trivial ratio is $1/2$. Is it true that for every $k \ge 5$ and every $\varepsilon > 0$, any single-pass streaming algorithm that $(1/2+\varepsilon)$-approximates Max-$k$-Monarchy uses $s = \Omega(\sqrt{n})$ bits of space?

## Known

Singer (Nine lower bound conjectures on streaming approximation algorithms for CSPs, arXiv:2510.10714, Conjecture 7): "For every k >= 5 and eps > 0, every single-pass streaming algorithm which (1/2 + eps)-approximates Max-kMonarchy uses Omega(sqrt(n)) space." The matching lower bound is known in the sketching model (Chou, Golovnev, Sudan, Velingker, Velusamy, "Sketching Approximability of (Weak) Monarchy Predicates", 2022): for $k \ge 5$ no sublinear sketch $(1/2+\varepsilon)$-approximates in $o(\sqrt{n})$ space. Conjecture 7 asks for the same bound against general single-pass streaming algorithms, which is open. An $o(n)$-space streaming algorithm for the problem is discussed in Singer-Tulsiani-Velusamy; the 2026 optimal single-pass CSP lower bounds of Singer-Tulsiani-Velusamy (arXiv:2604.08731) address a different (linear-space) regime and do not settle this $\sqrt{n}$ conjecture. Distinct from the Conjecture 1 entry CS-E-STRM-0013 (random-order Max-Cut) from the same paper. arXiv and web searches in December 2026 (including an arXiv title search) found no resolution.

## Sources

- [Nine lower bound conjectures on streaming approximation algorithms for CSPs](https://arxiv.org/abs/2510.10714)
