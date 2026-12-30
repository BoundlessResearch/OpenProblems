# Does sketching-resistance imply streaming-resistance for every Boolean CSP predicate family?

## Question

For a Boolean predicate $P:\{0,1\}^k\to\{0,1\}$, an $n$-variable instance of $\mathrm{Max\text{-}CSP}(P)$ is a stream of constraints, each applying $P$ to $k$ signed variables; its value is the maximum fraction of constraints satisfiable by one assignment, and the trivial (random-assignment) ratio is $\rho(P)=|P^{-1}(1)|/2^k$. A predicate is sketching-resistant if every composable-sketch streaming algorithm that beats the ratio $\rho(P)$ by any fixed $\varepsilon>0$ requires $\Omega(\sqrt{n})$ space, and streaming-resistant if every single-pass streaming algorithm that beats it by $\varepsilon$ requires $\Omega(n)$ space. Is every sketching-resistant Boolean predicate family also streaming-resistant?

## Known

The problem is Conjecture 8 in Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for CSPs" (arXiv:2510.10714, 2025), a SIGACT-News-style column; stated verbatim: "Every predicate family Pi which cannot be nontrivially approximated by o(sqrt(n))-space sketching algorithms (a la CGSV24) also cannot be nontrivially approximated by o(n)-space streaming algorithms." The paper presents it as open and makes no claim to prove it (the author "would not be surprised if this conjecture is false"). Sketching lower bounds matching the basic-LP / random-assignment thresholds are known (Chou, Golovnev, Sudan, Velingker, Velusamy); whether sketching lower bounds transfer to general single-pass streaming at the $\Omega(n)$ scale is the content of the conjecture. The companion dichotomy of Singer, Tulsiani and Velusamy (arXiv:2509.17926) is itself conjectural. Distinct from the on-site entry CS-E-STRM-0094, which records the already-proved lower-bound direction of a related dichotomy (a basic-LP integrality gap forces $\Omega(n)$ single-pass streaming space, after Singer, Tulsiani and Velusamy arXiv:2604.08731); this entry is the general sketching-resistance implies streaming-resistance conjecture. Distinct also from the other lower-bound conjectures in Singer's column. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Nine lower bound conjectures on streaming approximation algorithms for CSPs](https://arxiv.org/abs/2510.10714)
- [Sketching approximations and LP approximations for finite CSPs are related](https://arxiv.org/abs/2509.17926)
