# Apéry's $\zeta(3)$ approximants: is $\gcd(d_n a_n, d_n b_n) = e^{o(n)}$?

## Question

Let $(a_n)$ and $(b_n)$ be the Apéry sequences for $\zeta(3)$, defined by $(n+1)^3u_{n+1}=(34n^3+51n^2+27n+5)u_n-n^3u_{n-1}$ with $a_0=0,a_1=6$ and $b_0=1,b_1=5$, and let $d_n=\operatorname{lcm}(1,\dots,n)^3$, so that $d_na_n,d_nb_n\in\mathbb Z$. Is it true that $\gcd(d_na_n,d_nb_n)=e^{o(n)}$, i.e. $\log\gcd(d_na_n,d_nb_n)/n\to0$?

## Known

In Apéry's 1979 proof of the irrationality of $\zeta(3)$, the approximants satisfy $d_na_n,d_nb_n\in\mathbb Z$ with $d_n=\operatorname{lcm}(1,\dots,n)^3$, yielding the classical irrationality-measure bound; a subexponential common factor would control how much cancellation can sharpen that bound. The conjecture was posed as part of the Ramanujan Challenge benchmark (Shalyt et al., The Ramanujan Challenge For AI, arXiv:2607.09721) and recorded as still open by Sorani et al. (Ramanujan Challenge Results, arXiv:2610.40551, Conjecture 2): "Among the evaluated submissions, Conjecture 2 received only partial solutions, and it remains open." No 2025–2026 proof is known. Caveats: the conjecture has an AI-benchmark origin, and the statement relies on Apéry's integrality theorem that $d_na_n$ and $d_nb_n$ are integers.

## Sources

- [Ramanujan Challenge Results: AI-Assisted Evaluation Pipeline for Multi-Format Proofs](https://arxiv.org/abs/2610.40551)
- [The Ramanujan Challenge For AI](https://arxiv.org/abs/2607.09721)
