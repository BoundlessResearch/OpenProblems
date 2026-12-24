# Chen–Zhu conjecture: is $\tfrac{13}{66}\pi(s(a,b))\le\pi(a,b)\le\tfrac12\pi(s(a,b))$ for primes of the form $ax+by$?

## Question

For coprime positive integers $a,b$ let $T(a,b)=\{ax+by: x,y\in\mathbb Z_{\ge0}\}$ and $s(a,b)=ab-a-b$. Let $\pi(a,b)$ be the number of primes in $T(a,b)$ that are $\le s(a,b)$, and $\pi(N)$ the number of primes $\le N$. Is it true that for all coprime $b>a\ge3$, $$\frac{13}{66}\,\pi(s(a,b))\le\pi(a,b)\le\frac12\,\pi(s(a,b))\,?$$

## Known

Chen and Zhu (*Primes of the form $ax+by$*, arXiv:2506.03620; published in *Frontiers in Combinatorics and Number Theory* 1 (2026), 16–25, doi:10.3934/fcnt.2026002) prove $\pi(a,b)>0.005\,s(a,b)/\log s(a,b)$ for $b>a\ge3$, $\gcd(a,b)=1$, prove the fixed-$a$ asymptotic $\pi(a,b)=(\frac12-\frac{1}{2(a-1)}+o(1))\pi(s(a,b))$ as $b\to\infty$ (Theorem 1.1), and state in the abstract: "We conjecture that 13/66 π(s(a,b)) ≤ π(a,b) ≤ 1/2 π(s(a,b)) for all b>a≥3, gcd=1". In the published journal version this is split into Conjecture 1.4 (lower bound, equality iff $(a,b)=(3,166)$) and Conjecture 1.5 (upper bound, equality iff $(a,b)=(3,5)$); the bundled Lean 4 statement formalizes the two-sided inequality without the iff-equality clauses. They note $\pi(2,3)=0$ and $\pi(2,b)=1$ for odd $b\ge5$. Independently verified extremal values: $(3,166)$ gives $s=329$, $\pi(3,166)=13$, $\pi(329)=66$ (ratio $13/66$ exactly), and $(3,5)$ gives $s=7$, $\pi(3,5)=2$, $\pi(7)=4$ (ratio $1/2$ exactly); a check over $3\le a<b<90$ found no violations. Partial progress and follow-ups: Chen and Zhu (*Int. J. Number Theory* 22(2), 2026, 307–317, doi:10.1142/S1793042126500181, Theorem 1.5) prove the upper bound $\pi(a,b)\le\frac12\pi(s(a,b))$ for all $a\le 10$ (via $\pi^*(a,b)\ge\frac12\pi(s(a,b))$); Ding, Zhai and Zhao (*J. Théor. Nombres Bordeaux* 37(1), 2025, 357–371, doi:10.5802/jtnb.1324) prove $\pi(a,b)\sim\frac12\pi(s(a,b))$ as $a\to\infty$; Ding, Komatsu and Liu (arXiv:2510.01781) generalize Chen–Zhu to $\ell$-numerical semigroups in intervals with small solutions; and Honghu Liu (*Note on primes of the form $ax+by$*, *Lithuanian Math. J.*, July 2026, doi:10.1007/s10986-026-09723-4) has a confirmed bibliographic entry, though the full text is inaccessible here (so any GRH claim remains unverified). No proof of the two-sided conjecture was found in arXiv and web searches in December 2026.

## Sources

- [Primes of the form $ax+by$](https://arxiv.org/abs/2506.03620)
- [Primes of the form $ax+by$ in certain intervals with small solutions](https://arxiv.org/abs/2510.01781)
- [Primes of the form ax+by (Frontiers in Combinatorics and Number Theory 1, 2026, 16-25)](https://www.aimsciences.org/article/doi/10.3934/fcnt.2026002)
- [The number of primes not in a numerical semigroup (Int. J. Number Theory 22(2), 2026, 307-317)](https://www.worldscientific.com/doi/10.1142/S1793042126500181)
