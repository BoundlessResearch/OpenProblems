# Tight Asymptotic Maximum Number of Maximal 2-String Runs in a Double String

## Question

What is the tight asymptotic maximum number of maximal $2$-string runs ($2$-str runs) in a double string $(S_1, S_2)$ of length $n$, and in particular is this maximum bounded by $O(n)$—closing the $\log n$ gap between the $\Omega(n)$ lower bound and the $O(n \log n)$ upper bound?

## Known

From the source abstract (DOI:10.4230/LIPIcs.CPM.2020.3):

> "A tandem repeat is an occurrence of two adjacent identical substrings."


- **Definitions:** A double string of length $n$ is a pair of parallel length-$n$ strings $(S_1, S_2)$. A $2$-str tandem repeat ($2$-str TR) of period $p \ge 1$ starting at position $i$ in $S_1$ occurs when $S_1[i \dots i+p-1] = S_2[i+p \dots i+2p-1]$ (and symmetrically starting in $S_2$, changing the total count by at most a factor of $2$). A $2$-str run $(i, j, p)$ ($1 \le i \le j \le n - 2p + 1$) consists of consecutive $2$-str TRs of period $p$ starting at every $\ell \in [i, j]$, and is *maximal* if it cannot be extended left to $i-1$ or right to $j+1$.
- **Unlike 1D strings, period transitivity fails:** Characters within consecutive $2$-str TRs of the same $2$-str run can drift across $S_1$ and $S_2$, so 1D periodicity arguments (such as Bannai et al.'s $\rho(n) \le n$ proof via Lyndon roots) do not apply directly.
- **Known bounds:** Amir, Butman, Landau, Marcus, and Sokol (CPM 2020, Lemmas 4–6; journal version *Algorithmica* 2023) proved that maximal $2$-str runs of the same period $p$ cannot overlap in $S_1$, yielding an $O(n \log n)$ upper bound via the harmonic sum $\sum_{p=1}^{n/2} n/p$, and gave a Fibonacci-string lower bound construction $(S_1 = S_2)$ with $\Theta(n)$ maximal $2$-str runs. They explicitly highlighted closing this $\log n$ gap as an open problem (CPM 2020, Section 2.1 Remark, p. 3:4).

## Sources

- Amihood Amir, Ayelet Butman, Gad M. Landau, Shoshana Marcus, and Dina Sokol, *"Double String Tandem Repeats"*, 31st Annual Symposium on Combinatorial Pattern Matching (CPM 2020), LIPIcs Vol. 161, pp. 3:1–3:13 (`10.4230/LIPIcs.CPM.2020.3`), Section 2 and Section 2.1 Remark (pp. 3:2–3:4); journal version in *Algorithmica* 85 (2023).
