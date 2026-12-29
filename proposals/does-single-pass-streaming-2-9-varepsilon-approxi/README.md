# Does single-pass streaming $(2/9+\varepsilon)$-approximation of Max-3-AND require $\Omega(\sqrt{n})$ space?

## Question

Max-3-AND is the Boolean Max-CSP whose predicate is the conjunction of three literals ($x_1\wedge x_2\wedge x_3$ composed with all sign patterns). An $n$-variable instance is a stream of constraints, each a scope of three variables with signs; its value is the maximum fraction of constraints satisfiable by a single assignment. A single-pass streaming algorithm reads the constraints once in order using $s$ bits of memory and outputs a value $v$; it $\alpha$-approximates the instance if $\alpha\cdot\mathrm{val}\le v\le\mathrm{val}$ with probability at least $2/3$. Is it true that for every $\varepsilon>0$, every single-pass streaming algorithm that $(2/9+\varepsilon)$-approximates Max-3-AND uses $s=\Omega(\sqrt{n})$ bits of space?

## Known

The problem is Conjecture 6 in Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for CSPs" (arXiv:2510.10714, 2025), a SIGACT-News-style column collecting open streaming lower-bound conjectures; stated verbatim: "For every eps > 0, every single-pass streaming algorithm which (2/9 + eps)-approximates Max-3-AND uses Omega(sqrt(n)) space." The ratio $2/9$ is the best achievable by $O(\log n)$-space linear sketching (Chou, Golovnev, Sudan, Velingker, Velusamy), and the matching $\Omega(\sqrt{n})$ space lower bound is known in the sketching model for $(2/9+\varepsilon)$-approximation; extending it to arbitrary single-pass streaming algorithms for all $\varepsilon>0$ is open. The 2026 optimal single-pass CSP lower bounds of Singer, Tulsiani and Velusamy (arXiv:2604.08731) address a different (linear-space) regime and do not settle this $\sqrt{n}$ conjecture. Distinct from the sibling conjectures from the same paper already on the site: CS-E-STRM-0013 (Conjecture 1, random-order Max-Cut). arXiv and web searches in December 2026 (including an arXiv title search) found no resolution.

## Sources

- [Nine lower bound conjectures on streaming approximation algorithms for CSPs](https://arxiv.org/abs/2510.10714)
