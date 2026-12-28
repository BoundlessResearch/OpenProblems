# Is the Abelian repetition threshold $\mathrm{ART}(k)$ strictly above the Samsonov-Shur lower bound for every alphabet size $k\ne5$?

## Question

For $1<\alpha\le2$ an $\alpha$-A-power is a word $vuv'$ with $v$ and $v'$ Abelian equivalent and $|vuv'|/|vu|=\alpha$; for $\alpha>2$ it is (under the *strong* fractional Abelian power convention used in the Lean formalization, matching Petrova–Shur and coinciding with semistrong for $\alpha\le 2$) $u_1\cdots u_qu'$ with $q=\lfloor\alpha\rfloor$, $u_1,\dots,u_q$ Abelian equivalent, $u'$ Abelian equivalent to a prefix of $u_1$ and $|u_1\cdots u_qu'|/|u_1|=\alpha$. The Abelian repetition threshold $\mathrm{ART}(k)$ is the infimum of the $\alpha$ such that some infinite word over $k$ letters contains no $\beta$-A-power with $\beta>\alpha$. Is $\mathrm{ART}(k)$ strictly larger than the Samsonov-Shur bound ($11/3$, $2$, $9/5$ for $k=2,3,4$ and $(k-2)/(k-3)$ for $k\ge5$) for every $k\ge2$ with $k\ne5$?

## Known

A. V. Samsonov and A. M. Shur ("On Abelian repetition threshold", RAIRO Theor. Inform. Appl. 46 (2012)) proved $\mathrm{ART}(2)\ge11/3$, $\mathrm{ART}(3)\ge2$, $\mathrm{ART}(4)\ge9/5$ and $\mathrm{ART}(k)\ge(k-2)/(k-3)$ for $k\ge5$, and conjectured equality. E. A. Petrova and A. M. Shur ("Abelian Repetition Threshold Revisited", arXiv:2109.09306; CSR 2022) study Abelian power-free languages with random walks in prefix trees and state verbatim: "we conjecture that the lower bounds for ART(k) by Samsonov and Shur are not tight for all k except for k=5 and prove this conjecture for k=6,7,8,9,10. Namely, we show that ART(k) > (k-2)/(k-3) in all these cases." Their more precise Conjecture 2 predicts $\mathrm{ART}(2)>11/3$, $2<\mathrm{ART}(3)\le5/2$, $\mathrm{ART}(4)>9/5$, $\mathrm{ART}(5)=3/2$, $4/3<\mathrm{ART}(6)<3/2$ and $\mathrm{ART}(k)=(k-3)/(k-4)$ for $k\ge7$; they note that no exact value of $\mathrm{ART}(k)$ is known and that finding the exact values "is the main challenge in the topic". Upper bounds come from morphic constructions; Currie and Rampersad (arXiv:2312.16665) give an 8-letter morphism with Abelian repetition threshold below $1.8$. The open cases are $k\in\{2,3,4\}$ and $k\ge11$. Related site entries: CS-D-LANG-0061 (long abelian cubes over two letters), CS-D-LANG-0136 (Shur's conjecture on power-free languages). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Abelian Repetition Threshold Revisited](https://arxiv.org/abs/2109.09306)
- [On Abelian repetition threshold](https://www.numdam.org/item/ITA_2012__46_1_147_0)
- [Abelian repetition threshold of 8-letter words (Currie and Rampersad)](https://arxiv.org/abs/2312.16665)
