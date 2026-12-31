# The Symons–Rajput–Browne conjecture: do $h$-cover bivariate bicycle codes satisfy the distance bounds $d\le d_h\le hd$?

## Question

A bivariate bicycle (BB) code is a CSS quantum LDPC code built from two polynomials $A,B$ in a pair of commuting cyclic-shift matrices over $\mathbb{F}_2$, with parity-check matrices $H_X=[A\mid B]$ and $H_Z=[B^{\top}\mid A^{\top}]$ (so $H_XH_Z^{\top}=0$); its parameters are $[[n,k,d]]$, where the distance $d$ is the minimum Hamming weight of a nontrivial logical operator, i.e. of a vector in $\ker H_Z\setminus\operatorname{im} H_X^{\top}$ (and symmetrically for the $Z$-type operators). Given a base $[[n,k,d]]$ BB code, an $h$-cover is the BB code whose Tanner graph is an $h$-fold covering graph of the base Tanner graph; it has parameters $[[hn,k_h,d_h]]$ with $k_h\ge k$. Is it true that for every base BB code and every integer $h\ge1$, the $h$-cover code satisfies $d\le d_h\le hd$?

## Known

Symons, Rajput and Browne (Sequences of Bivariate Bicycle Codes from Covering Graphs, arXiv:2511.13560, November 2025) introduce the $h$-cover construction, extend the covering maps to chain maps, and prove: $k_h\ge k$ for every $h$; the upper bound $d_h\le hd$ when $h$ is odd; and the lower bound $d\le d_h$ when $h$ is odd and $k_h=k$. The upper bound for even $h$, the lower bound outside the case ($h$ odd, $k_h=k$), and hence the full two-sided bound for all $h$, are left open and supported only by numerical evidence. Bivariate bicycle codes are an active area since the gross code $[[144,12,12]]$ of Bravyi, Cross, Gambetta, Maslov, Rall and Yoder (Nature 2024), with several 2026 follow-ups on their logical structure and distance. arXiv title/abstract and web searches in December 2026 found no proof of the general conjecture. Related site entry CS-F-QC-0049 concerns a different iterative quantum LDPC construction.

In the primary source ([arXiv:2511.13560](https://arxiv.org/abs/2511.13560)), the authors state verbatim: "We conjecture it is always true that an $h$-cover BB code of a base $[[n,k,d]]$ BB code obeys the distance bounds $d \leq d_h \leq hd$."

## Sources

- [Sequences of Bivariate Bicycle Codes from Covering Graphs](https://arxiv.org/abs/2511.13560)
- [High-threshold and low-overhead fault-tolerant quantum memory](https://arxiv.org/abs/2308.07915)
