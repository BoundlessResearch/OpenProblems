# Does directed orienteering admit a polynomial-time constant-factor approximation?

## Question

An instance of (rooted) directed orienteering is a finite asymmetric metric $(V,d)$ (with $d(u,u)=0$ and the triangle inequality, but not necessarily $d(u,v)=d(v,u)$), nonnegative rewards on $V$, a start vertex $s$ and a budget $B$; a feasible solution is a walk starting at $s$ of total length at most $B$, and its value is the total reward of the distinct vertices it visits. Is there a constant $\alpha$ and a polynomial-time algorithm that always returns a feasible walk of value at least $\mathrm{OPT}/\alpha$? (In the point-to-point version the walk must also end at a given vertex $t$.)

## Known

Blauth and Mousavi (A Constant-Factor Approximation for Directed Latency, arXiv:2512.15473v2, June 2026, Sec. 1.1) describe orienteering with "a start (and possibly end) location" and note that undirected orienteering has a $(2+\varepsilon)$-approximation (Chekuri, Korula and Pál); of the directed version they write: "we do not know of any constant-factor approximation for this problem and only a logarithmic approximation is known [NR11; CKP12]". Nagarajan and Ravi (The directed orienteering problem, Algorithmica 2011) give an $O(\log^2 n/\log\log n)$ approximation in polynomial time; Chekuri, Korula and Pál give $O(\log^2\mathrm{OPT})$, and $O(\log\mathrm{OPT})$ is achievable in quasi-polynomial time. This record and the Lean statement use the rooted version (fixed start, free end). A constant-factor approximation for the point-to-point version yields one for the rooted version by trying every end vertex; the converse is not known, so the rooted question is formally the weaker one. arXiv and web searches (December 2026) found no constant-factor algorithm. Directed travelling-salesman problems on the site: CS-F-OPT-0017 (ATSP).

## Sources

- [A Constant-Factor Approximation for Directed Latency](https://arxiv.org/abs/2512.15473)
