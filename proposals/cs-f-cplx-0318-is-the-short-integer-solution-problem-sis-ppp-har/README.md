# Is the Short Integer Solution problem (SIS) PPP-hard?

## Question

SIS: given $q\ge2$, $n,m\ge1$ with $2^m>q^n$, a bound $\beta$ with $\beta^2\ge m$ and $A\in\mathbb Z_q^{n\times m}$, find a nonzero $r\in\mathbb Z^m$ with $\|r\|_2\le\beta$ and $Ar\equiv0\pmod q$ (a solution exists: two distinct 0/1 vectors collide mod $q$). Is there a polynomial-time search reduction from PIGEONHOLE CIRCUIT (given a circuit $C:\{0,1\}^n\to\{0,1\}^n$, find $x$ with $C(x)=0^n$ or $x\ne y$ with $C(x)=C(y)$) to SIS, i.e. is SIS PPP-hard?

## Known

Sotiraki, Zampetakis and Zirdelis (PPP-Completeness with Connections to Cryptography, FOCS 2018, arXiv:1808.06407, Section 4): "the SIS problem is contained in PPP by its collision-resistance nature but it is unknown if it is also PPP-hard." They prove that BLICHFELDT and constrained SIS (cSIS) are PPP-complete and weak-cSIS is PWPP-complete; since SIS is in PWPP, a positive answer would place PPP inside PWPP. Regime: the source defines SIS with $m>2n\log_2 q$; the statement here uses the wider pigeonhole regime $m>n\log_2 q$, which contains it, so a hardness proof for either regime answers the question. Czyżewska, Drabik, Sokołowski and Węgrzycki (arXiv:2610.25338) give subexponential algorithms for dense pigeonhole problems including SIS, which does not settle hardness. arXiv and web searches in December 2026 found no resolution. Related entries: a complete problem for TFNP (CS-F-CPLX-0259) and Pigeonhole Equal Sums (CS-F-OPT-0037).

## Sources

- [PPP-Completeness with Connections to Cryptography](https://arxiv.org/abs/1808.06407)
- [Subexponential Algorithms for Total Search Problems in the Dense Pigeonhole Regime](https://arxiv.org/abs/2610.25338)
