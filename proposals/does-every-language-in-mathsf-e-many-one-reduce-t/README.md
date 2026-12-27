# Does every language in $\mathsf{E}$ many-one reduce to a polynomial-size DNF language?

## Question

Let $\mathsf{E}=\mathrm{DTIME}(2^{O(n)})$. Say a language $L'$ is a polynomial-size DNF language if there is a non-uniform family of DNF formulas $\{\varphi_m\}$, with $\varphi_m$ over $m$ variables and of size at most $\mathrm{poly}(m)$, such that $\varphi_m$ decides $L'$ on inputs of length $m$. Is it true that for every language $L\in\mathsf{E}$ there is a polynomial-size DNF language $L'$ with $L\le_m L'$ (a polynomial-time many-one reduction)?

## Known

This is Question 1.3 of Li, Ren and Zhong (arXiv:2609.23228, September 2026), stated verbatim: "Is it possible that for every language $L\in\mathsf{E}$, there is a language $L'$ computable by a (non-uniform family of) polynomial-size DNF, such that $L\le_m L'$?" The authors introduce it as an "innocent-looking question" that is open, in a paper on proof-complexity generators and demi-bits. Because polynomial-size DNFs are a very weak non-uniform model, a positive answer would be surprising; the question probes how much the many-one reduction can compensate for the weakness of the target class. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Many Proof Complexity Generators Inside One Demi-Bits Generator](https://arxiv.org/abs/2609.23228)
