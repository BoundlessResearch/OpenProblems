# Does the Cohen–Watson 22-rule rewriting system for signed base-4 arithmetic terminate (RTA open problem #65)?

## Question

Over constants $0,1,2,3,\bar 1$ (for $-1$) and binary symbols $+,*,\cdot$ (with $x\cdot y$ read as $4x+y$), consider the 22 rules of the termination problem database entry TRS_Standard/Secret_06_TRS/cime1: $0*x\to0$, $1*x\to x$, $2*2\to1\cdot0$, $3*x\to x\cdot(\bar1*x)$, $\bar1*\bar1\to1$, $2*\bar1\to\bar1\cdot2$, $(x\cdot y)*z\to(x*z)\cdot(y*z)$, $(y+z)*x\to(x*y)+(x*z)$, $0+x\to x$, $x+x\to2*x$, $1+2\to3$, $1+\bar1\to0$, $2+\bar1\to1$, $3+x\to1\cdot(\bar1+x)$, $(x\cdot y)+z\to x\cdot(y+z)$, $(2*x)+x\to3*x$, $(\bar1*x)+x\to0$, $(2*x)+(\bar1*x)\to x$, $\bar1\cdot3\to\bar1$, $x\cdot\bar1\to(\bar1+x)\cdot3$, $0\cdot x\to x$, $x\cdot(y\cdot z)\to(x+y)\cdot z$. Is this (plain, non-AC) term rewriting system terminating?

## Known

Marché and Zantema ("The Termination Competition", RTA 2007, LNCS 4533, pp. 303–313), on this system submitted as a challenge to the termination competition: "Its termination status is unknown, and is indeed the problem #65 in the RTA List of Open Problems." The system comes from Cohen and Watson ("An Efficient Representation of Arithmetic for Term Rewriting", RTA 1991, LNCS 488). The RTA list entry (RTALooP #65) carries no solved marker, and no termination tool is known to have proved cime1 terminating. Other RTA list problems on the site: termination of a single linear rule (#21, CS-D-LANG-0093), modularity of total termination (#86, CS-D-LANG-0082), hyper-recurrent $\lambda$-terms (#53, CS-D-LANG-0077) and strong sequentiality (#8, CS-D-LANG-0114); see also uniform termination of one-rule string rewriting (CS-D-LANG-0041). arXiv and web searches in December 2026 found no resolution.

## Sources

- [The Termination Competition (Marché and Zantema, RTA 2007)](https://pure.tue.nl/ws/files/2272691/Metis212168.pdf)
- [RTA List of Open Problems, problem #65](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/65.html)
