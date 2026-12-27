# Is there an information-computation gap between $m=d+1$ and $m\sim d^{3/4}n^{1/4}$ for planted heteroskedastic linear regression?

## Question

In the planted model of Compton and Schramm, the design vectors are i.i.d. isotropic Gaussian, $X_i\sim N(0,I_d)$ for $i=1,\dots,n$, and the labels are $Y_i=\langle X_i,\beta\rangle+\varepsilon_i$, where $m$ chosen samples are noiseless ($\varepsilon_i=0$) and the remaining $n-m$ samples carry independent standard Gaussian noise ($\varepsilon_i\sim N(0,1)$); the identities of the noiseless samples and the regressor $\beta$ are unknown. Information-theoretically, $m=d+1$ noiseless samples already determine $\beta$ exactly (with probability one the design is in general position). The question is whether there is an information-computation gap: is it true that no polynomial-time estimator can recover $\beta$ to squared error $\ll d/n$ (or exactly) throughout the regime $d+1\le m\ll d^{3/4}n^{1/4}$, even though it is information-theoretically possible there, so that efficient recovery requires $m\gtrsim d^{3/4}n^{1/4}$?

## Known

Spencer Compton and Tselil Schramm ("Algorithms for adaptive and heteroskedastic linear regression at the computational threshold", arXiv:2608.18402, August 2026; revised September 2026) give a polynomial-time estimator achieving squared error $\tilde{O}((nd^3/m^4)^{1/3})$ (rate $\tilde{O}((nd^3/m^4)^{1/6})$) once $m\gg d^{3/4}n^{1/4}$, together with a nearly matching statistical-query (SQ) lower bound indicating that no efficient (SQ) algorithm does appreciably better below that threshold. They write verbatim: "We conjecture that recovering beta up to error << sqrt(d/n) (or exactly) may have an information-computation gap between m=d+1 and m ~ d^{3/4} n^{1/4}, as is suggested by our near-matching polynomial-time estimator and statistical query (SQ) lower bound." The information-theoretic threshold $m=d+1$ and the conjectured computational threshold $m\sim d^{3/4}n^{1/4}$ differ by a polynomial factor, which would be the size of the gap. The SQ lower bound is evidence, not a proof of hardness for all polynomial-time algorithms, so the gap remains a conjecture. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Algorithms for adaptive and heteroskedastic linear regression at the computational threshold](https://arxiv.org/abs/2608.18402)
