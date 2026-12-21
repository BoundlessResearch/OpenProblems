# Is the $\sigma^3+2$ minimum cyclic-BWT run bound attained by an order-4 successor-bispecial string for every $\sigma\ge 3$?

## Question

Over an alphabet $\Sigma=\{0,\dots,\sigma-1\}$, a cyclic string $S$ is successor-bispecial of order $k$ if every $(k-1)$-gram $u$ has right-extension set $\{u[0],(u[0]+1)\bmod\sigma\}$. Let $r_c(S)$ be the number of runs in the cyclic Burrows–Wheeler transform $\mathrm{cBWT}(S)$. In the exact-length regime $|S|=2\sigma^{k-1}$ (each allowed $k$-gram occurring once), Date and Zatesko prove $r_c(S)\ge\sigma^{k-1}+2$ for every $\sigma\ge 3$. For every alphabet size $\sigma\ge 3$, does there exist an exact-length ($n=2\sigma^3$) successor-bispecial cyclic string of order $k=4$ over $\Sigma$ attaining the minimum $r_c(S)=\sigma^3+2$?

## Known

Vinicius Tikara Venturi Date and Leandro Miranda Zatesko, "Successor-bispecial strings with minimum Burrows–Wheeler transform runs" (arXiv:2602.20949, 2026), §7, prove the lower bound $r_c(S)\ge\sigma^{k-1}+2$ (Theorem 1/3.1) and construct attaining families for $k=3$ (all $\sigma\ge 3$) and for $k=5$ ($\sigma\in\{3,4\}$), but show that for $k=4$ and all $\sigma\ge 3$ their canonical candidate $L_{\sigma,4}$ fails LF-validity. They state verbatim: "It is also open whether the k = 4 obstruction is only a failure of Lσ,k or reflects a broader limitation on low-run constructions at order 4." This belongs to the suffixient-set versus BWT-runs line ($\chi\le 2r$). The nearest site entry CS-E-IR-0026 (completely unclustered binary BWTs) is distinct. This is a niche extremal-words problem; the paper frames the broader open problem as characterizing all $(\sigma,k)$ for which $\sigma^{k-1}+2$ is attainable. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Successor-bispecial strings with minimum Burrows–Wheeler transform runs](https://arxiv.org/abs/2602.20949)
